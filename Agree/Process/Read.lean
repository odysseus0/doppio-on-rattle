-- `send_read`, `fits_read` and `read_wp` follow lemmas about `write` in Rattle's demo, which are
-- Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import Agree.Process.Buffer
public import Agree.Process.Write

/-!
# `read`

Doppio reads its input into pages that `mmap` gave it. In Rattle's model the world's reply holds the
result and the bytes that were written. There may be more bytes than the result says, also when the
call fails, but never more than there is room for. Doppio's contract allows all of this: an error or
a number, and any change within the buffer.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel ChangedIn Mapped HasAt)

/-! ## The request -/

section
variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {pins : List Pin} {S : Scope} {fd start count : U64}

abbrev readRow : Signature :=
  ⟨.read, .wide, [Signature.fd .readable, .outReceived 2, .long], .always, [], .reads⟩

/-- Room for `size` bytes. -/
def readRoom (start : U64) (size : Nat) : Marshalled :=
  ⟨.output size, some (outAtLeast [⟨start, size, .write⟩] (min · size)), some size⟩

abbrev askRead (fd count : U64) : Request :=
  .syscall .read [.value fd, .output count.toNat, .value count] false

abbrev lentRead (fd start count : U64) : List Marshalled :=
  [lentWord fd, readRoom start count.toNat, lentWord count]

/-- No rule about descriptors applies to a file that was opened by name for reading. -/
theorem unwatched_read {x : State} (loose : x.lowestFds = false)
    (live : (x.since i x.fds).fdState fd.toNat = .live)
    (kind : ((x.since i x.fds).fdInfo fd.toNat).kind = some .named)
    (access : ((x.since i x.fds).fdInfo fd.toNat).access = some O_RDONLY) {args ask} :
    readRow.onTable i x [fd, start, count] args ask =
      readingSignals i fd.toNat x (x.recordRoom args) ask := by
  simp [Signature.onTable, FdUse.around, keepingPromises,
    Signature.fdPromises, Signature.transferPromises, Signature.fd, Param.fdRefusal,
    State.notFound, FdNeed.refusal, FdNeed.takesPath, FdInfo.lacks, Param.goodFd,
    State.goodFd, Signature.success, FdUse.closesOne, FileKind.reads, argNat, live, kind, access,
    Signature.onFiles, loose]

theorem send_read {x : State} (low : start.toNat ≤ taskSize) (loose : x.lowestFds = false)
    (keeps : x.keepsIds = false)
    (live : (x.since i x.fds).fdState fd.toNat = .live)
    (kind : ((x.since i x.fds).fdInfo fd.toNat).kind = some .named)
    (access : ((x.since i x.fds).fdInfo fd.toNat).access = some O_RDONLY)
    (settled : x.freedUnder ⟨start, count.toNat, .write⟩ = []) :
    (readRow.invoke i x [fd, start, count] (fun _ => true)
      (marshalArg [fd, start, count])).bind (syscallReturn i u) =
      .ask (.pinLoose ⟨start, count.toNat, .write⟩) fun _ => .ask (.unpin (·.kind == .write)) fun _ =>
        (readingSignals i fd.toNat x (x.recordRoom (lentRead fd start count))
          (drainThenSend i readRow (fun _ => true) (lentRead fd start count))).bind
            fun a => syscallReturn i u a.result := by
  have room : marshalArg [fd, start, count] (.outReceived 2, start) =
      .ret (readRoom start count.toNat) := by
    show KernelProg.ret (Marshalled.mk (.output (totalSize [⟨start, count.toNat, .write⟩])) _ _) = _
    rfl
  have freed : fillingFreed (α := SyscallReply) x.mm (outputs (lentRead fd start count))
      (readRow.filled (lentRead fd start count)) = fun c => c := by
    funext c
    have : (outputs (lentRead fd start count)).flatMap x.freedUnder = [] := by
      show x.freedUnder _ ++ [] = []
      rw [List.append_nil]
      exact settled
    rw [fillingFreed, this]
    rfl
  have start_ : pinOutputs (lentRead fd start count) =
      .ask (.pinLoose ⟨start, count.toNat, .write⟩) fun _ => .ret () := by
    have user : (!(start.toNat ≤ᵇ taskSize)) = false := by simp [(leb_iff ..).2 low]
    have pin : pinData ⟨start, count.toNat, .write⟩ =
        .ask (.pinLoose ⟨start, count.toNat, .write⟩) .ret := by
      simp only [pinData, demandUserStart, user]
      rfl
    show Linux.forM _ [Buffer.mk start count.toNat .write] = _
    simp only [Linux.forM, void, pin]
    rfl
  have attrs {args c} : attrsAround i x .read [fd, start, count] args c = c := by
    simp [attrsAround, keeps]
  simp only [Signature.invoke]
  show (KernelProg.bind (fillingFreed x.mm (outputs (lentRead fd start count))
      (readRow.filled (lentRead fd start count)) ((pinOutputs (lentRead fd start count)).bind fun _ =>
        KernelProg.bind _ fun _ => _)) _).bind _ = _
  rw [freed, start_, unwatched_read loose live kind access, attrs]
  show KernelProg.ask _ (fun _ => .ask _ fun _ => KernelProg.bind (KernelProg.bind
    (readingSignals i fd.toNat x (x.recordRoom (lentRead fd start count))
      (drainThenSend i readRow (fun _ => true) (lentRead fd start count))) _) _) = _
  refine congrArg (KernelProg.ask _) (funext fun _ => congrArg (KernelProg.ask _) (funext fun _ => ?_))
  refine (bind_assoc' ..).trans (congrArg (KernelProg.bind _) (funext fun a => ?_))
  have silent : a.signal.filter (readRow.mayRaise [fd, start, count]) = none :=
    Option.filter_eq_none_iff.2 fun _ _ => nofun
  simp only [silent]
  rfl

theorem fits_read {descriptors : List Nat} (a : SyscallReply) :
    wellFormedReply (fun _ => true) (lentRead fd start count) a = true ↔
      Shaped descriptors (askRead fd count) a := by
  obtain ⟨result, outputs, raised⟩ := a
  cases outputs with
  | nil => exact ⟨nofun, fun ⟨_, e, _⟩ => nomatch e⟩
  | cons bytes more =>
    cases more with
    | cons => exact ⟨nofun, fun ⟨_, e, _⟩ => nomatch e⟩
    | nil =>
      have total : totalSize [⟨start, count.toNat, .write⟩] = count.toNat := rfl
      show ((((bytes.length ≤ᵇ totalSize [⟨start, count.toNat, .write⟩]) &&
        (isErrno result || min result.toNat count.toNat ≤ᵇ bytes.length) && true && true) && true) &&
          (isErrno result || (result.toNat ≤ᵇ count.toNat && true))) = true ↔ _
      simp only [total, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, leb_iff]
      constructor
      · rintro ⟨⟨fits, least⟩, most⟩
        refine ⟨bytes, rfl, fits, ?_⟩
        rcases least with error | least
        · exact .inl error
        rcases most with error | most
        · exact .inl error
        refine .inr ?_
        show result.toNat ≤ _
        omega
      · rintro ⟨_, e, fits, shape⟩
        cases e
        change isErrno result = true ∨ result.toNat ≤ _ at shape
        refine ⟨⟨fits, shape.imp_right fun _ => ?_⟩, shape.imp_right fun _ => ?_⟩ <;> omega
end

/-! ## The reply -/

section
variable {ω : Type} {rights : Footprint} {W : World interface ω} {S : Scope} {args : List (List UInt8)}
  {waits : Prop} {i : Nat} {descriptors : List Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {pins : List Pin} {fd start count : U64}
universe w

/-- **The question to the world and its reply.** -/
theorem reading_wp (honest : Honest W i descriptors waits) (r : Ready v.kernel i)
    (granted : v.Intact S.linux pins) {old : List Byte}
    (room : PointsTo v.kernel.space rights v.mem .write start.toNat old)
    (size : count.toNat = old.length) {more : Option Nat}
    (kind : ((v.kernel.since i v.kernel.fds).fdInfo fd.toNat).kind = some .named)
    {k : SyscallReply → M UserRegs}
    (rest : ∀ (a : SyscallReply) bytes readings, a.outputs = [bytes] → bytes.length ≤ count.toNat →
      (isErrno a.result = true ∨ a.result.toNat ≤ bytes.length) →
      KernelProgWp rights S.linux W (goal.{w} args waits) i Q (k a) pins
        (filled v i (askRead fd count) a start.toNat bytes readings)) :
    KernelProgWp rights S.linux W (goal.{w} args waits) i Q
      ((readingSignals i fd.toNat v.kernel more
        (drainThenSend i readRow (fun _ => true) (lentRead fd start count))).bind k) pins v := by
  let new : Reading := ⟨i, fd.toNat, v.kernel.fds, more, []⟩
  let test := fun (a : SyscallReply) (y : State) =>
    admitIf (fun a => ((y.readings.find? (·.thread == i)).getD new).fits y a || more.isNone || y.dying
      || y.refuses a.result) a (setReading i [] y)
  have passes (a : SyscallReply) : orRefusal test a (setReading i [new] v.kernel) =
      some (setReading i [] (setReading i [new] v.kernel)) := by
    have named : new.fits (setReading i [new] v.kernel) a = true := by
      have : new.kind (setReading i [new] v.kernel) = some .named := kind
      rw [Reading.fits, this]
      rfl
    have first : ((setReading i [new] v.kernel).readings.find? (·.thread == i)).getD new = new := by
      simp [setReading, new]
    simp only [orRefusal, test, first, named, admitIf, Bool.true_or, ite_true, Option.some_or]
  refine get_wp (k := fun x => (atRequest (setReading i [new]) (KernelProg.interpret (onReply test)
    (_ : M SyscallReply))).bind k) granted ?_
  simp only [KernelProg.bind, r.singleThreaded, r.stores.1, sendAndReceive, Result.interruptible,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
  refine change_wp (k := fun x => (atRequest (setReading i [new]) (KernelProg.interpret (onReply test)
    (_ : M SyscallReply))).bind k) (ite_eq_left (beq_iff_eq.2 r.single)) ⟨granted, id⟩ ?_
  simp only [KernelProg.bind, r.uncut, Bool.false_eq_true, ↓reduceIte]
  refine honest.ask_wp (v := v) (.read fd count) (g := setReading i [new])
    (admit := fun a y => (admitIf (wellFormedReply (fun _ => true) (lentRead fd start count)) a y).bind
      (orRefusal test a)) (ready := (·.signalPending i))
    (k := fun a => (KernelProg.interpret (onReply test) (unmarshal (lentRead fd start count) _ a)).bind k)
    ⟨granted, switchTo_kept rfl rfl rfl⟩ r.calm ?_ ?_ ?_
  · exact fun a shape => ⟨_, by rw [admitIf, ite_eq_left ((fits_read a).2 shape)]; exact passes a⟩
  all_goals
    intro a x admitted
    obtain ⟨_, first, second⟩ := Option.bind_eq_some_iff.1 admitted
    obtain ⟨fits, rfl⟩ := admitIf_some.1 first
    cases (passes a).symm.trans second
  · exact ⟨granted, switchTo_kept rfl rfl rfl⟩
  obtain ⟨bytes, outputs, short, shape⟩ := (fits_read (descriptors := descriptors) a).1 fits
  have target := room.take bytes.length
  have length : (old.take bytes.length).length = bytes.length := by
    rw [List.length_take]
    omega
  have grants := target.granted
  have writes := target.writes
  rw [length] at grants writes
  have next := rest a bytes (setReading i [] (setReading i [new] v.kernel)).readings outputs short shape
  obtain ⟨result, _, raised⟩ := a
  cases outputs
  show KernelProgWp _ _ _ _ _ _ (.ask (.store start (bytes.take count.toNat)) fun _ => k _) _ _
  rw [List.take_of_length_le short]
  refine ⟨(Bool.and_true _).trans grants, ?_, ?_⟩
  · rw [View.loc, Buffer.loc_eq]
    exact writes
  · rw [View.loc, Buffer.loc_eq]
    exact next

/-- **`read`** from a file that was opened by name for reading, into bytes that the process can write. -/
theorem read_wp (honest : Honest W i descriptors waits)
    (rdi : Param.int.truncate (u.gpr.get .rdi) = fd) (rsi : u.gpr.get .rsi = start)
    (rdx : u.gpr.get .rdx = count) (low : start.toNat ≤ taskSize) (r : Ready v.kernel i)
    (loose : v.kernel.lowestFds = false) (keeps : v.kernel.keepsIds = false)
    (live : (v.kernel.since i v.kernel.fds).fdState fd.toNat = .live)
    (kind : ((v.kernel.since i v.kernel.fds).fdInfo fd.toNat).kind = some .named)
    (access : ((v.kernel.since i v.kernel.fds).fdInfo fd.toNat).access = some O_RDONLY)
    (settled : v.kernel.freedUnder ⟨start, count.toNat, .write⟩ = []) {old : List Byte}
    (room : PointsTo v.kernel.space rights v.mem .write start.toNat old)
    (size : count.toNat = old.length)
    (rest : ∀ (a : SyscallReply) bytes readings, a.outputs = [bytes] → bytes.length ≤ count.toNat →
      (isErrno a.result = true ∨ a.result.toNat ≤ bytes.length) →
      Resumed Q (returned u a.result)
        (filled v i (askRead fd count) a start.toNat bytes readings)) :
    KernelProgWp rights S.linux W (goal.{w} args waits) i Q
      ((toWord (doSyscall .any S i u .read)).bind (syscallReturn i u)) [] v := by
  subst rdi rsi rdx
  refine toWord_wp (perform_wp (use := .outReceived 2) (size ▸ refuses_held room :) ?_)
  erw [send_read low loose keeps live kind access settled]
  have grants := grants_one (S := S) room
  rw [← size] at grants
  refine ⟨grants, fun _ _ => ?_⟩
  let pin : Pin :=
    { Buffer.pin ⟨u.gpr.get .rsi, (u.gpr.get .rdx).toNat, .write⟩ v.kernel.space with loose := true }
  have granted : v.Intact S.linux [pin] := grants.pin (pins := []) rfl
  show KernelProgWp _ _ _ _ _ _ (KernelProg.bind _ _) [pin] _
  refine reading_wp honest r granted room size kind ?_
  intro a bytes readings outputs short shape
  refine finish_wp ?_ granted (rest a bytes readings outputs short shape)
  exact { r with }
end

/-! ## Doppio's `read` -/

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {args : List (List UInt8)}
  {waits : Prop} {code : List (Nat × List Byte)} {subset : InstrSet} {config : UserConfig}
  {scope : Scope} {W : World interface ω} {side : Side}
universe w

/-- **Rattle's Linux answers `read` as Doppio's contract admits.** -/
theorem answers_read (honest : Honest W B.thread B.descriptors waits) :
    Answers (surroundings.{w} B args waits code subset config scope W) f args p0 side .read := by
  intro p u v next mid _ number touch _ outcome here w rcx r11 plain entry
  have l : Linked B p.input v := here.link
  have quiet : Quiet v.kernel B.thread := here.quiet
  have ⟨held, rdi, rsi, rdx, _, _⟩ := here.arguments entry
  obtain ⟨g, isInput, isFd, some_, mapped, outcome⟩ := outcome
  obtain ⟨t, fds, table⟩ := l.table
  /- The descriptor. -/
  have ⟨small, live, kind, access⟩ := table.input g isInput
  have fd : Param.int.truncate (w.gpr.get .rdi) = g.fd := by
    rw [rdi, isFd]
    refine BitVec.eq_of_toNat_eq ?_
    simp only [Param.truncate, Bits.zext, BitVec.toNat_setWidth]
    omega
  have ⟨state, info⟩ := table.since_live (i := B.thread) fds live small l.loose.1
  /- The buffer. -/
  have ⟨old, b⟩ := l.buffered mapped (fun x there => here.held there) touch
  have size : p.m.data.regs.rdx.toBitVec.toNat = old.length := b.size.symm
  refine call_wp (c := .read) nofun number held l.passes ?_
  refine read_wp honest fd rsi rdx ?_ (l.ready quiet) l.loose.1 l.loose.2.2 state (info ▸ kind)
    (info ▸ access) b.settled b.room size ?_
  · have ⟨_, first, _⟩ := b.room.at (k := 0) (by rw [b.size]; exact some_)
    have := (l.reach first).2.2
    show p.m.data.regs.rsi.toBitVec.toNat ≤ _
    unfold taskSize pageBytes at *
    omega
  intro a bytes readings outputs short shape
  have ⟨s, space, footprint, rel⟩ := here.memory
  have ⟨changed, _⟩ := b.mem (s' := s) short mapped here.apart rel space footprint space footprint
  have ⟨fails, reads⟩ := outcome _ changed
  have quiet' : Quiet (filled v B.thread (askRead g.fd p.m.data.regs.rdx.toBitVec) a
      p.m.data.regs.rsi.toBitVec.toNat bytes readings).kernel B.thread := { quiet with }
  /- What is left once the record is dealt with. -/
  have ends {input : Option Input} (outcome : Outcome p next mid a.result _ input)
      (link : Linked B input (filled v B.thread (askRead g.fd p.m.data.regs.rdx.toBitVec) a
        p.m.data.regs.rsi.toBitVec.toNat bytes readings)) :=
    here.back plain entry outcome quiet' here.apart
      (fun s' space' footprint' => (b.mem short mapped here.apart rel space footprint space' footprint').2)
      (fun x low => store_other fun inside => Nat.not_lt.2 (b.stored short inside).1 low) link
  have before : Recorded B.thread p.input (asked v B.thread (askRead g.fd p.m.data.regs.rdx.toBitVec)).trace :=
    l.record.quiet rfl fun _ => rfl
  cases error : isErrno a.result with
  | true =>
    refine ends (fails _ ?_) (l.filled b short (fun _ h => h)
      (before.quiet rfl fun _ => ite_eq_right fun fine => by simp [error] at fine))
    have := leb_iff.1 error
    rw [BitVec.msb_eq_decide, decide_eq_true_eq]
    have : 2 ^ 64 - 4095 ≤ BitVec.toNat a.result := this
    omega
  | false =>
    have most := shape.resolve_left (by simp [error])
    let got : ByteArray := ⟨((bytes.take a.result.toNat).map UInt8.ofBitVec).toArray⟩
    have count : got.size = a.result.toNat := by
      show ((bytes.take a.result.toNat).map UInt8.ofBitVec).toArray.size = _
      simp [most]
    have result : BitVec.ofNat 64 got.size = a.result := by
      rw [count]
      simp
    have outcome := reads got (by rw [count]; exact Nat.le_trans most short) ?_
    · rw [result] at outcome
      refine ends outcome (l.filled b short (fun t h => ?_) ?_)
      · exact { h with only := nofun, input := fun g' e => by cases e; exact h.input g isInput }
      · rw [isInput] at before
        have ⟨one, all⟩ := before.reads (e := .reply B.thread (askRead g.fd p.m.data.regs.rdx.toBitVec) a) rfl
          (ite_eq_left ⟨rfl, rfl, error⟩)
        refine ⟨one, all.trans ?_⟩
        have back : got.data.toList.map (·.toBitVec) = bytes.take a.result.toNat := by
          simp [got, Function.comp_def]
        simp [outputs, shown, ← back]
        rfl
    · intro k small
      have small : k < a.result.toNat := by simpa [got, most] using small
      have at_k := ConLecheX86.Start.getElem?_storeBytes_in (m := p.m.data.dmem)
        (a := p.m.data.regs.rsi.toBitVec) (bs := bytes.map UInt8.ofBitVec) (i := k)
        (by rw [List.length_map]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt short (BitVec.isLt _)))
        (by rw [List.length_map]; omega)
      rw [at_k]
      simp [got]
end
end Agree
