-- The lemmas under "From Rattle's proof of its demo" are Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import Agree.ProcessKernelCalls

/-!
# `write`

Doppio writes bytes of its own image to descriptor 1 or 2. In Rattle's model the call returns some
number or an error, or a signal (SIGPIPE, SIGXFSZ) ends the process. Doppio's contract allows any
answer, so the proof has to show only that the call is defined and changes nothing else.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel)

/-! ## The table of descriptors -/

section
variable {descriptors : List Nat} {input : Option Input} {t : FdTable} {x : State} {i n : Nat}

/-- With no call under way, what the table says of a live number is sure. -/
theorem Table.steady (h : Table descriptors input t) (live : t.slots.get n = .live) :
    t.steady n = .live := by
  simp [FdTable.steady, FdTable.mayBeClosed, FdTable.closers, h.idle.1, h.idle.2, live]

theorem Table.since_live (h : Table descriptors input t) (fds : x.fds = some t)
    (live : t.slots.get n = .live) (small : n < 2 ^ 31) (loose : x.lowestFds = false) :
    (x.since i x.fds).fdState n = .live ∧ (x.since i x.fds).fdInfo n = t.files.info.get n := by
  have finish : t.finish i = t := by
    have idle := h.idle.1
    cases t
    simp only at idle
    simp [FdTable.finish, idle]
  have state : (x.since i x.fds).fdState n = .live := by
    have small' : ¬ 2 ^ 31 ≤ n := by omega
    simp [State.fdState, State.since, fds, FdTable.since, FdTable.of, finish, Table.get_ofFn,
      h.steady live, loose, FdState.unless, small']
  refine ⟨state, ?_⟩
  rw [State.fdInfo, state]
  simp [State.since, fds, FdTable.since, FdTable.of]
end

/-! ## From Rattle's proof of its demo -/

section
variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {pins : List Pin} {S : Scope} {fd start count : U64} {bytes : List Byte}

/-- A call with one buffer, which does not fault. -/
theorem perform_wp {call needs use locks raises fds} {k : U64 → M UserRegs} {a b c : U64} {more}
    (good : v.kernel.bufferMustFault
      (use.buffer [Param.int.truncate a, use.truncate b, c] (use.truncate b)) = false)
    (rest : KernelProgWp f S.linux W goal i Q
      ((Signature.invoke
      ⟨call, .wide, [Signature.fd needs, use, .long], locks, raises, fds⟩ i v.kernel
      [Param.int.truncate a, use.truncate b, c] (fun _ => true)
      (marshalArg [Param.int.truncate a, use.truncate b, c])).bind k) [] v) :
    KernelProgWp f S.linux W goal i Q
      ((Signature.perform
      ⟨call, .wide, [Signature.fd needs, use, .long], locks, raises, fds⟩ i
      (a :: b :: c :: more)).bind k) [] v := by
  refine get_wp rfl ?_
  show KernelProgWp _ _ _ _ _ _
    (KernelProg.bind (if (false || (_ && MmState.bufferMustFault _ _ || false)) = true
    then _ else _) _) _ _
  erw [good, Bool.and_false]
  exact rest

def lentWord (w : U64) : Marshalled := ⟨.value w, none, none⟩

def sentBytes (bytes : List Byte) (most : Nat) : Marshalled := ⟨.input bytes, none, some most⟩

theorem lend_bytes {size : Nat} (low : start.toNat ≤ taskSize) :
    marshalIn pinData [⟨start, size, .read⟩] (some size) =
      .ask (.pinLoose ⟨start, size, .read⟩) fun bytes => .ret (sentBytes (bytes ++ []) size) := by
  simp only [marshalIn, mapM, pinData, demandUserStart, (leb_iff ..).2 low]
  rfl

abbrev writeRow : Signature :=
  ⟨.write, .wide, [Signature.fd .writable, .inCounted 2, .long], .always,
    [.sigpipe, .sigxfsz], .writes⟩

/-- No rule about descriptors applies to a file of which nothing is known. -/
theorem unwatched_write {x : State} (loose : x.lowestFds = false)
    (live : (x.since i x.fds).fdState fd.toNat = .live)
    (kind : ((x.since i x.fds).fdInfo fd.toNat).kind = none)
    (access : ((x.since i x.fds).fdInfo fd.toNat).access = none) {args ask} :
    writeRow.onTable i x [fd, start, count] args ask = ask := by
  simp [Signature.onTable, FdUse.around, keepingPromises,
    Signature.fdPromises, Signature.transferPromises, Signature.fd, Param.fdRefusal,
    State.notFound, FdNeed.refusal, FdInfo.lacks, Param.goodFd, State.goodFd, Signature.success,
    FdUse.closesOne, argNat, live, kind, access, Signature.onFiles, loose]

theorem send_write {x : State} (low : start.toNat ≤ taskSize) (loose : x.lowestFds = false)
    (live : (x.since i x.fds).fdState fd.toNat = .live)
    (kind : ((x.since i x.fds).fdInfo fd.toNat).kind = none)
    (access : ((x.since i x.fds).fdInfo fd.toNat).access = none) :
    (writeRow.invoke i x [fd, start, count] (fun _ => true)
      (marshalArg [fd, start, count])).bind (syscallReturn i u) =
          .ask (.pinLoose ⟨start, count.toNat, .read⟩) fun bytes =>
      ((drainThenSend i writeRow (fun _ => true)
          [lentWord fd, sentBytes (bytes ++ []) count.toNat, lentWord count]).bind
        fun a => (forM (raiseOnSelf i none) (a.signal.filter (writeRow.mayRaise [])).toList).bind
          fun _ =>
          .ret a.result).bind (syscallReturn i u) := by
  simp only [Signature.invoke, unwatched_write loose live kind access]
  show ((((marshalIn pinData [⟨start, _, _⟩] _).bind _).bind _).bind _).bind _ = _
  exact lend_bytes low ▸ rfl

structure Sent (size : Nat) (a : SyscallReply) : Prop where
  outputs : a.outputs = []
  most : isErrno a.result = true ∨ a.result.toNat ≤ size

theorem fits_sent {size : Nat} : (a : SyscallReply) →
    (wellFormedReply (fun _ => true) [lentWord fd, sentBytes bytes size, lentWord count] a =
        true ↔ Sent size a)
  | ⟨result, [], raised⟩ => by
    show (isErrno result || (result.toNat ≤ᵇ size && true)) = true ↔ _
    rw [Bool.and_true, Bool.or_eq_true, leb_iff]
    exact ⟨fun most => ⟨rfl, most⟩, fun sent => sent.most⟩
  | ⟨_, _ :: _, _⟩ => ⟨nofun, fun sent => nomatch sent.outputs⟩

/-- **`write` of bytes that the process can read**, to a descriptor of which nothing is known. -/
theorem write_wp (rdi : Param.int.truncate (u.gpr.get .rdi) = fd) (rsi : u.gpr.get .rsi = start)
    (rdx : u.gpr.get .rdx = count) (low : start.toNat ≤ taskSize) (r : Ready v.kernel i)
    (loose : v.kernel.lowestFds = false)
    (live : (v.kernel.since i v.kernel.fds).fdState fd.toNat = .live)
    (kind : ((v.kernel.since i v.kernel.fds).fdInfo fd.toNat).kind = none)
    (access : ((v.kernel.since i v.kernel.fds).fdInfo fd.toNat).access = none)
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (size : count.toNat = bytes.length)
    (x : Exchange W goal i (.syscall .write [.value fd, .input bytes, .value count] false)
      (Sent bytes.length) v fun a after =>
        (∀ number, a.signal = some number → number = SIGPIPE ∨ number = SIGXFSZ →
          goal.post after.trace (.killed number)) ∧
        ∀ pending, Ready (holding after pending).kernel i →
          Resumed Q (returned u a.result) (holding after pending)) :
    KernelProgWp f S.linux W goal i Q
      ((toWord (doSyscall .any S i u .write)).bind (syscallReturn i u)) [] v := by
  subst rdi rsi rdx
  refine toWord_wp (perform_wp (use := .inCounted 2) (size ▸ refuses_held buffer :) ?_)
  erw [send_write low loose live kind access, size]
  have granted := (grants_one (S := S) buffer).pin (pins := []) rfl
  refine borrow_wp buffer ?_
  rw [List.append_nil, bind_assoc']
  refine handOver_wp r granted rfl x fits_sent ?_
  rintro a ⟨_, _, _⟩ _ rfl rfl ⟨dies, post⟩
  show KernelProgWp _ _ _ _ _ _ (((forM _ (Option.toList _)).bind _).bind _) _ _
  cases found : a.signal.filter (writeRow.mayRaise []) with
  | none => exact finish_wp (v := ⟨_, _, _⟩) r granted (post _ r)
  | some number =>
    have ⟨raised, fatal⟩ := Option.filter_eq_some_iff.1 found
    have which : number = SIGPIPE ∨ number = SIGXFSZ := by simpa [Signature.mayRaise, Raise.allows] using fatal
    exact incur_wp (v := ⟨_, _, _⟩) r granted which (dies _ raised which) post
end

/-! ## Doppio's `write` -/

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {args : List (List UInt8)}
  {waits : Prop} {code : List (Nat × List Byte)} {subset : InstrSet} {config : UserConfig}
  {scope : Scope} {W : World interface ω} {side : Side}
universe w

/-- The bytes of the program's image can be read. -/
theorem Linked.imageBytes {input : Option Input} {v : View interface State} (l : Linked B input v)
    {la n : Nat} (inside : ∀ k < n, f.image (la + k)) : ∃ bytes : List Byte, bytes.length = n ∧
      PointsTo v.kernel.space (rights B.pages.space) v.mem .read la bytes := by
  let at_ := fun k => v.mem.get ((v.kernel.space.lookup .read (la + k)).getD 0)
  refine ⟨(List.range n).map at_, by simp, ⟨fun k b found => ?_⟩⟩
  obtain ⟨j, here, e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ found)
  obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.1 here
  rw [List.length_range] at small
  rw [List.getElem_range] at e
  have ⟨a, held⟩ := l.image (inside k small)
  exact ⟨a, held, by rw [← e]; simp [at_, held], trivial⟩

/-- **Rattle's Linux answers `write` as Doppio's contract admits.** -/
theorem answers_write (honest : Honest W B.thread B.descriptors waits)
    (facts : ∀ t, side.calls .write t → CallFacts .write t) :
    Answers (surroundings.{w} B args waits code subset config scope W) f args p0 side .write := by
  intro p u v next mid _ number touch calls outcome here w rcx r11 plain entry
  have l : Linked B p.input v := here.link
  have quiet : Quiet v.kernel B.thread := here.quiet
  have held : w.gpr.get .rax = p.m.data.regs.rax.toBitVec := here.reg entry .rax
  have rdi : w.gpr.get .rdi = p.m.data.regs.rdi.toBitVec := here.reg entry .rdi
  have rsi : w.gpr.get .rsi = p.m.data.regs.rsi.toBitVec := here.reg entry .rsi
  have rdx : w.gpr.get .rdx = p.m.data.regs.rdx.toBitVec := here.reg entry .rdx
  have some : 0 < p.m.data.regs.rdx.toNat := facts _ calls
  obtain ⟨which, inside⟩ := touch
  obtain ⟨t, fds, table⟩ := l.table
  /- The descriptor. -/
  have live := table.output _ which
  have fd : Param.int.truncate (w.gpr.get .rdi) = p.m.data.regs.rdi.toBitVec := by
    rw [rdi]
    refine BitVec.eq_of_toNat_eq ?_
    have : p.m.data.regs.rdi.toBitVec.toNat = p.m.data.regs.rdi.toNat := rfl
    simp only [Param.truncate, Bits.zext, BitVec.toNat_setWidth]
    omega
  have ⟨state, info⟩ := table.since_live (i := B.thread) fds live.1 (by omega) l.loose.1
  /- The bytes. -/
  have flat := no_wrap fun k small => (B.image _ (inside k small)).1
  have ⟨bytes, size, buffer⟩ := l.imageBytes (la := p.m.data.regs.rsi.toBitVec.toNat)
    fun k small => flat k small ▸ inside k small
  have ⟨_, first⟩ := l.image (inside 0 some)
  have low := (l.reach first).2.2
  refine call_wp (c := .write) nofun number held l.passes ?_
  refine write_wp fd rsi rdx ?_ (l.ready quiet) l.loose.1 state (info ▸ live.2.1) (info ▸ live.2.2)
    buffer size.symm ?_
  · have := flat 0 some
    show p.m.data.regs.rsi.toBitVec.toNat ≤ _
    unfold taskSize pageBytes at *
    omega
  refine honest.exchange (.write _ _ _) (fun a shape => ⟨shape.1, shape.2⟩) fun a _ =>
    ⟨fun _ raised which => goal_killed ⟨raised, which⟩, fun pending ready => ?_⟩
  exact here.same plain entry (outcome a.result) ready.toQuiet rfl rfl
    (((l.noted rfl fun _ => rfl).noted rfl fun _ => rfl).holding pending)
end
end Agree
