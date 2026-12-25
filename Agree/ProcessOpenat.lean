-- `pinRead_wp` and `openat_perform` adapt lemmas that are Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import Agree.ProcessKernelCalls

/-!
# `openat`

Doppio opens the file that its command line names, for reading, from the current directory. In
Rattle's model the kernel reads the name byte by byte and asks the world, and the reply is an error
or a new descriptor, which joins the table. SIGXFSZ may end the process. Doppio's contract allows
any error and any number below 2^63, and starts the record of the input with the name.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel CStr)

/-! ## The table of descriptors -/

section
variable {descriptors : List Nat} {input : Option Input} {t : FdTable} {x y : State} {i n : Nat}
  {file : FdInfo}

/-- The call of thread `i` that will return a new descriptor, with nothing else under way. -/
def openingCall (i : Nat) (slots : FdSlots) : FdCall := ⟨i, .returns, 1, 0, slots, .const 0⟩

/-- The table while that call is under way. -/
def begun (i : Nat) (t : FdTable) : FdTable := { t with calls := [openingCall i t.slots] }

/-- The table with a new file at the number `n`. -/
def gained (n : Nat) (file : FdInfo) (t : FdTable) : FdTable :=
  { FdTable.note (n, file) t with slots := t.slots.set n .live }

/-- The request puts the call in the table. -/
theorem begin_idle (idle : t.calls = []) : FdTable.begin i .returns 1 t = begun i t := by
  simp [FdTable.begin, idle, begun, openingCall, FdWork.firstSeen]

/-- The reply takes it out again. -/
theorem finish_begun (idle : t.calls = []) : FdTable.finish i (begun i t) = t := by
  cases t
  simp only at idle
  simp [FdTable.finish, begun, openingCall, idle]

/-- The new number was not live, and it is all that changes in the table. -/
theorem giveAll_begun (idle : t.calls = [] ∧ t.reused = []) (small : n < 2 ^ 31) :
    (FdTable.note (n, file) (begun i t)).giveAll i (2 ^ 31) [n] =
      if t.slots.get n = .live then none else some (gained n file t) := by
  obtain ⟨slots, calls, reused, files⟩ := t
  obtain ⟨rfl, rfl⟩ := idle
  have none' : n - 2 ^ 31 = 0 := by omega
  by_cases live : slots.get n = .live
  · simp [FdTable.giveAll, FdTable.give, FdTable.call, FdTable.note, begun, openingCall, passesOver, none',
      FdCall.lost, live, FdTable.mayBeClosed, FdTable.closers, FdCall.closes]
  · simp [FdTable.giveAll, FdTable.give, FdTable.call, FdTable.note, begun, openingCall, passesOver, none',
      FdCall.lost, live, FdTable.finish, FdTable.install, FdTable.touch, FdTable.changeAll, gained]

/-- **The reply to `openat`**: an error leaves the table as it was before the call, and a number must
be new and below 2 ^ 31. -/
theorem giveFds_begun (fds : x.fds = some (begun i t)) (idle : t.calls = [] ∧ t.reused = [])
    (loose : x.lowestFds = false ∧ x.fdLimit = none) :
    giveFds i 0 [] x = some { x with fds := some t } ∧
      giveFds i 0 [(n, file)] x = if n < 2 ^ 31 ∧ t.slots.get n ≠ .live then
        some { x with fds := some (gained n file t) } else none := by
  constructor
  · simp [giveFds, tryOnFds, fds, FdTable.giveAll, finish_begun idle.1]
  · by_cases small : n < 2 ^ 31
    · have given : FdTable.giveAll i 2147483648 [n] _ = _ :=
        giveAll_begun (i := i) (file := file) idle small
      have big : ¬ 2 ^ 31 ≤ n := by omega
      simp only [giveFds, tryOnFds, fds, loose.1, loose.2, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, given]
      by_cases live : t.slots.get n = .live <;> simp [given, live, small, big]
    · have big : 2 ^ 31 ≤ n := by omega
      simp [giveFds, small, big]

/-- The file at the new number is the one that the call says, for nobody else was at the table. -/
theorem installed_begun (fds : x.fds = some (begun i t)) :
    x.installed i (some t) n file = (n, file) := by
  obtain ⟨info, access, mark⟩ := file
  cases mark <;> simp [State.installed, fds, FdTable.installed, FdTable.displaced, begun, openingCall,
    FdTable.call, FdCall.lost, FdCall.installsEarly]

/-- The table after a successful `openat`. -/
theorem Table.gained {fd : BitVec 64} {name : List UInt8} (h : Table descriptors none t)
    (small : fd.toNat < 2 ^ 31) (new : t.slots.get fd.toNat ≠ .live) (kind : file.kind = some .named)
    (access : file.access = some O_RDONLY) :
    Table descriptors (some ⟨name, fd, .empty, false⟩) (Agree.gained fd.toNat file t) := by
  have others : ∀ n, n = 1 ∨ n = 2 → n ≠ fd.toNat := fun n which e =>
    new (e ▸ (h.output n which).1)
  refine ⟨h.idle, nofun, fun n which => ?_, ?_⟩
  · have := h.output n which
    simpa [Agree.gained, FdTable.note, Table.get_set', others n which] using this
  · rintro _ ⟨⟩
    simp [Agree.gained, FdTable.note, Table.get_set', small, kind, access]

end

/-! ## The name -/

section
variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {pins : List Pin} {S : Scope}

/-- Reading and pinning bytes that the process can read. -/
theorem pinRead_wp {start : U64} {bytes : List Byte} {k : List Byte → M UserRegs}
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (rest : KernelProgWp f S.linux W goal i Q (k bytes)
      (Buffer.pin ⟨start, bytes.length, .read⟩ v.kernel.space :: pins) v) :
    KernelProgWp f S.linux W goal i Q ((pinRead start bytes.length).bind k) pins v := by
  refine ⟨grants_one buffer, fun seen same => ?_⟩
  rw [View.loc, Buffer.loc_eq]
  exact (buffer.seen same).symm ▸ rest

/-- **Reading a string** gives the bytes before its first zero, or the first `left` bytes. It pins
only what it reads. -/
theorem pinString_wp {k : List Byte → M UserRegs} : ∀ {left : Nat} {a : U64} {seen bytes : List Byte}
    {pins : List Pin}, 0#8 ∉ bytes →
    (∀ j b, (bytes ++ [0#8])[j]? = some b →
      PointsTo v.kernel.space f v.mem .read (a + BitVec.ofNat 64 j).toNat [b]) →
    (∀ pin ∈ pins, pin.buffer.kind = .read) →
    (∀ pins, (∀ pin ∈ pins, pin.buffer.kind = .read) →
      KernelProgWp f S.linux W goal i Q (k (seen.reverse ++ bytes.take left)) pins v) →
    KernelProgWp f S.linux W goal i Q ((pinString a seen left).bind k) pins v
  | 0, _, seen, _, _, _, _, reads, rest => by
    have done := rest _ reads
    rw [List.take_zero, List.append_nil] at done
    exact done
  | left + 1, a, seen, [], pins, _, held, reads, rest => by
    have first := held 0 0#8 rfl
    rw [BitVec.add_zero] at first
    rw [pinString]
    show KernelProgWp _ _ _ _ _ _ (((pinRead a 1).bind _).bind _) _ _
    rw [bind_assoc']
    refine pinRead_wp (bytes := [0#8]) first ?_
    have done := rest (Buffer.pin ⟨a, 1, .read⟩ v.kernel.space :: pins) fun pin member => ?_
    · rw [List.take_nil, List.append_nil] at done
      exact done
    rcases List.mem_cons.1 member with rfl | member
    · rfl
    · exact reads _ member
  | left + 1, a, seen, b :: bytes, pins, nonzero, held, reads, rest => by
    have first := held 0 b rfl
    have other : ([b] == [0#8]) = false := by
      have : b ≠ 0#8 := fun e => nonzero (e ▸ List.mem_cons_self)
      simpa using this
    rw [BitVec.add_zero] at first
    rw [pinString]
    show KernelProgWp _ _ _ _ _ _ (((pinRead a 1).bind _).bind _) _ _
    rw [bind_assoc']
    refine pinRead_wp (bytes := [b]) first ?_
    simp only [other]
    refine pinString_wp (bytes := bytes) (fun member => nonzero (List.mem_cons_of_mem _ member))
      (fun j c at_j => ?_) (fun pin member => ?_) fun pins reads => ?_
    · have := held (j + 1) c at_j
      rwa [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
        rw [BitVec.add_assoc, BitVec.add_comm 1#64, BitVec.ofNat_add]]
    · rcases List.mem_cons.1 member with rfl | member
      · rfl
      · exact reads _ member
    · simpa using rest pins reads

/-! ## The call -/

/-- The row of `openat` in Rattle's table of calls. -/
abbrev openatRow : Signature :=
  ⟨.openat, .small, [Signature.dirFd, .cString, .int, .int], .evenAlone, [.sigxfsz],
    .returns none (.opened 2) (.ifFlag 2 O_CLOEXEC)⟩

/-- Rattle clears the mode, the fourth argument, since no file is made. -/
theorem openat_eq {start : U64} (rdi : Param.int.truncate (u.gpr.get .rdi) = AT_FDCWD)
    (rsi : u.gpr.get .rsi = start) (rdx : u.gpr.get .rdx = 0#64) :
    ∃ registers, openatRow.words registers = [AT_FDCWD, start, 0#64, 0#64] ∧
    doSyscall .any S i u .openat = (openatRow.perform i registers).bind ofWord := by
  refine ⟨(syscallArgs u).set 3 0#64, ?_, ?_⟩
  · simp only [syscallArgs, List.map_cons, rsi, rdx, List.set, Signature.words, List.zip,
      List.zipWith, List.map_cons, List.map_nil]
    exact congrArg (· :: _) rdi
  · have flags : has (u.gpr.get .rdx) WILL_CREATE = false := by rw [rdx]; rfl
    show (external i .openat (if (!has (u.gpr.get .rdx) WILL_CREATE) = true then _ else _)) = _
    rw [flags]
    rfl

/-- The buffers do not fault, since the first byte of the name can be read. -/
theorem openat_perform {registers : List U64} {start : U64} {k : U64 → M UserRegs}
    (words : openatRow.words registers = [AT_FDCWD, start, 0#64, 0#64]) (some' : start ≠ 0#64)
    (first : (v.kernel.space.lookup .read start.toNat).isSome)
    (rest : KernelProgWp f S.linux W goal i Q
      ((openatRow.invoke i v.kernel [AT_FDCWD, start, 0#64, 0#64]
        (openatRow.result.allows [AT_FDCWD, start, 0#64, 0#64])
        (marshalArg [AT_FDCWD, start, 0#64, 0#64])).bind k) [] v) :
    KernelProgWp f S.linux W goal i Q ((openatRow.perform i registers).bind k) [] v := by
  refine get_wp rfl ?_
  simp only [words]
  have good : v.kernel.mm.bufferMustFault ⟨start, 8, .read⟩ = false := by
    have there : (v.kernel.pages.space.lookup .read start.toNat).isNone = false := by
      rw [Option.isNone_eq_false_iff]
      exact first
    simp [MmState.bufferMustFault, MmState.mustFault, there]
  have quiet : (openatRow.params.zip [AT_FDCWD, start, 0#64, 0#64]).any
      (v.kernel.argMustFault [AT_FDCWD, start, 0#64, 0#64]) = false := by
    simp [State.argMustFault, Param.buffer, Signature.dirFd, Signature.lateFd, good]
    simp [MmState.bufferMustFault]
  simp only [KernelProg.bind]
  erw [if_neg (Bool.eq_false_iff.1 quiet)]
  exact rest

/-- The new descriptors that a reply shows. -/
def newNumbers (a : SyscallReply) : Option (List Nat) :=
  some (if isErrno a.result then [] else [a.result.toNat])

/-- The arguments as the request shows them. -/
def openatArgs (name : List Byte) : List Marshalled :=
  [.value AT_FDCWD, .plain (.input name), .value 0#64, .value 0#64]

/-- Reading the arguments is reading the name. -/
theorem openat_args {start : U64} (some' : start ≠ 0#64) :
    mapM (marshalArg [AT_FDCWD, start, 0#64, 0#64])
      (openatRow.params.zip [AT_FDCWD, start, 0#64, 0#64]) =
        (pinString start [] PATH_MAX).bind fun name => .ret (openatArgs name) := by
  have null : (start == 0#64) = false := by simpa using some'
  have name : marshalArg [AT_FDCWD, start, 0#64, 0#64] (.cString, start) =
      (pinString start [] PATH_MAX).bind fun name => .ret (.plain (.input name)) := by
    rw [marshalArg, Param.isNull, null, Bool.and_false]
    rfl
  show (KernelProg.bind (marshalArg _ (.cString, start)) _).bind _ = _
  rw [name, bind_assoc', bind_assoc']
  rfl

/-- Descriptors are not followed, and no rule about them applies to a file named from the current
directory, so only the table is kept. -/
theorem openat_table {x : State} {start : U64} {name : List Byte} {c : M SyscallReply}
    (loose : x.lowestFds = false) (users : x.keepsIds = false) :
    openatRow.onTable i x [AT_FDCWD, start, 0#64, 0#64] (openatArgs name)
      (attrsAround i x .openat [AT_FDCWD, start, 0#64, 0#64] (openatArgs name) c) =
        givingFds i .returns 1 0 x.fds
          (newFd (leadingWord [AT_FDCWD, start, 0#64, 0#64] (openatArgs name)) (.opened 2)
            (.ifFlag 2 O_CLOEXEC)) newNumbers c := by
  have attrs : attrsAround i x .openat [AT_FDCWD, start, 0#64, 0#64] (openatArgs name) c = c := by
    simp [attrsAround, users]
  have away : ∀ y : State, y.fdInfo (AT_FDCWD.toNat) = .unknown := by
    intro y
    have closed : y.fdState AT_FDCWD.toNat = .free := by simp [State.fdState]
    rw [State.fdInfo, closed]
    rfl
  rw [attrs]
  simp only [Signature.onTable, Signature.onFiles, loose, Bool.not_false, Bool.true_or, if_true,
    FdUse.around, Option.map_none, Option.getD_none]
  rw [keepingPromises, if_pos]
  · rfl
  · generalize x.since i x.fds = y
    have none' : ∀ excused, openatRow.fdPromises y [AT_FDCWD, start, 0#64, 0#64]
        ((openatArgs name).map (·.arg.contents)) excused = [] := by
      intro excused
      have bad : y.goodFd AT_FDCWD.toNat .start = false := by
        simp only [State.goodFd, away]
        rfl
      simp [Signature.fdPromises, Signature.dirFd, Signature.lateFd, Param.fdRefusal, Param.goodFd,
        -BitVec.toNat_ofNat, bad, FdUse.closesOne, Signature.success]
    have still : ∀ apart, Signature.transferPromises y openatRow
        (argNat [AT_FDCWD, start, 0#64, 0#64] 0) apart = [] := by
      intro apart
      rw [Signature.transferPromises]
      simp only [show argNat [AT_FDCWD, start, 0#64, 0#64] 0 = AT_FDCWD.toNat from rfl, away]
      rfl
    rw [none', still]
    rfl

/-- The call once its name is read. No promise about descriptors applies. -/
theorem openat_invoke {x : State} {start : U64} {allowed : U64 → Bool} {k : U64 → M UserRegs}
    (some' : start ≠ 0#64) (loose : x.lowestFds = false) (users : x.keepsIds = false) :
    ∃ refusals : List Errno, (openatRow.invoke i x [AT_FDCWD, start, 0#64, 0#64] allowed
      (marshalArg [AT_FDCWD, start, 0#64, 0#64])).bind k =
    (pinString start [] PATH_MAX).bind fun name => unpinReads.bind fun _ =>
      ((givingFds i .returns 1 0 x.fds
          (newFd (leadingWord [AT_FDCWD, start, 0#64, 0#64] (openatArgs name)) (.opened 2)
            (.ifFlag 2 O_CLOEXEC)) newNumbers
          (drainThenSend i openatRow (fun result =>
            openatRow.admits [AT_FDCWD, start, 0#64, 0#64] (openatArgs name) allowed result
              || isRefusal refusals result) (openatArgs name))).bind
        fun a => (forM (raiseOnSelf i none) (a.signal.filter (openatRow.mayRaise [])).toList).bind
          fun _ => k a.result) := by
  refine ⟨if ((openatRow.params.zip [AT_FDCWD, start, 0#64, 0#64]).any fun y =>
    x.unreached (y.1.buffer [AT_FDCWD, start, 0#64, 0#64] y.2)) = true then EFAULT :: x.refusals
      else x.refusals, ?_⟩
  rw [Signature.invoke]
  show ((mapM _ _).bind _).bind _ = _
  rw [openat_args some', bind_assoc', bind_assoc']
  refine congrArg _ (funext fun name => ?_)
  show unpinReads.bind (fun _ => (((openatRow.onTable i x _ _ (attrsAround i x _ _ _ _)).bind
    fun a => (forM _ _).bind fun _ => .ret a.result)).bind k) = _
  rw [openat_table loose users]
  refine congrArg _ (funext fun _ => ?_)
  rw [bind_assoc']
  refine congrArg _ (funext fun a => ?_)
  rw [bind_assoc']
  rfl

/-- What the reply to `openat` does to the state, if it is a possible one. -/
def takeReply (i : Nat) (old : Option FdTable) (new : State → Nat → FdInfo) (a : SyscallReply)
    (x : State) : Option State :=
  giveFds i 0 ((if isErrno a.result then [] else [a.result.toNat]).zipIdx.map fun y =>
    x.installed i old y.1 (new (x.since i old) y.2)) x

/-- A lone thread sends its request at once, and the request puts the call in the table. -/
theorem openat_sends {old : Option FdTable} {new : State → Nat → FdInfo} {fits : U64 → Bool}
    {lent : List Marshalled} {k : SyscallReply → M UserRegs} (r : Ready v.kernel i)
    (granted : v.Intact S.linux pins)
    (rest : ∀ otherwise : M SyscallReply, KernelProgWp f S.linux W goal i Q
      (.ask (.send (.syscall .openat (lent.map (·.arg)) false) (onFds (FdTable.begin i .returns 1)))
        fun _ => .ask (.receive (.syscall .openat (lent.map (·.arg)) false)
          (fun a y => (admitIf (wellFormedReply fits lent) a y).bind
            (orRefusal (takeReply i old new) a)) (·.signalPending i)) fun a =>
          ((unmarshal lent otherwise a).interpret (onReply (takeReply i old new))).bind k) pins v) :
    KernelProgWp f S.linux W goal i Q
      ((givingFds i .returns 1 0 old new newNumbers (drainThenSend i openatRow fits lent)).bind k) pins
        v := by
  refine get_wp granted ?_
  simp only [KernelProg.bind, r.singleThreaded, r.stores.1, Bool.not_false, Bool.and_true, if_true]
  refine change_wp (if_pos (beq_iff_eq.2 r.single)) ⟨granted, id⟩ ?_
  simp only [KernelProg.bind, r.uncut]
  exact rest (askInterrupted i .openat fits lent)
end

/-! ## The reply -/

section
variable {i : Nat} {t : FdTable} {x y : State} {new : State → Nat → FdInfo} {a : SyscallReply}
  {name : List Byte} {start : U64} {refusals : List Errno}

/-- `takeReply` for a call that is alone in the table. -/
theorem takeReply_begun (fds : y.fds = some (begun i t)) (idle : t.calls = [] ∧ t.reused = [])
    (loose : y.lowestFds = false ∧ y.fdLimit = none) :
    takeReply i (some t) new a y = if isErrno a.result = true then some { y with fds := some t }
      else if a.result.toNat < 2 ^ 31 ∧ t.slots.get a.result.toNat ≠ .live then
        some { y with fds := some (gained a.result.toNat (new (y.since i (some t)) 0) t) } else none := by
  unfold takeReply
  split
  · exact (giveFds_begun (n := 0) (file := .unknown) fds idle loose).1
  · simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, installed_begun fds]
    exact (giveFds_begun fds idle loose).2

/-- Any error, or a number below 2 ^ 31. -/
theorem openat_fits {result : U64} :
    (openatRow.admits [AT_FDCWD, start, 0#64, 0#64] (openatArgs name)
      (openatRow.result.allows [AT_FDCWD, start, 0#64, 0#64]) result
        || isRefusal refusals result) = true ↔ isErrno result = true ∨ result.toNat < 2 ^ 31 := by
  have all : openatRow.admits [AT_FDCWD, start, 0#64, 0#64] (openatArgs name)
      (openatRow.result.allows [AT_FDCWD, start, 0#64, 0#64]) result =
        (isErrno result || result.toNat <ᵇ 2 ^ 31) := by
    have none' : openatRow.refusals [AT_FDCWD, start, 0#64, 0#64] ((openatArgs name).map (·.arg)) =
        [] := by
      simp [Signature.refusals, Signature.dirFd, Signature.lateFd, openatArgs, Param.refusals,
        Param.lacks, Param.needs]
    rw [Signature.admits, none']
    rfl
  rw [all]
  cases e : isErrno result <;> simp [isRefusal, e]

/-- **The replies that the kernel takes**, and the table after each. -/
theorem openat_takes (fds : y.fds = some (begun i t)) (idle : t.calls = [] ∧ t.reused = [])
    (loose : y.lowestFds = false ∧ y.fdLimit = none) :
    (admitIf (wellFormedReply (fun result =>
        openatRow.admits [AT_FDCWD, start, 0#64, 0#64] (openatArgs name)
          (openatRow.result.allows [AT_FDCWD, start, 0#64, 0#64]) result
            || isRefusal refusals result) (openatArgs name)) a y).bind
      (orRefusal (takeReply i (some t) new) a) = some x ↔
    a.outputs = [] ∧ (isErrno a.result = true ∧ x = { y with fds := some t } ∨
      isErrno a.result = false ∧ a.result.toNat < 2 ^ 31 ∧ t.slots.get a.result.toNat ≠ .live ∧
        x = { y with fds := some (gained a.result.toNat (new (y.since i (some t)) 0) t) }) := by
  have formed : wellFormedReply (fun result =>
        openatRow.admits [AT_FDCWD, start, 0#64, 0#64] (openatArgs name)
          (openatRow.result.allows [AT_FDCWD, start, 0#64, 0#64]) result
            || isRefusal refusals result) (openatArgs name) a = true ↔
      a.outputs = [] ∧ (isErrno a.result = true ∨ a.result.toNat < 2 ^ 31) := by
    rw [← openat_fits (start := start) (name := name) (refusals := refusals)]
    obtain ⟨result, outputs, raised⟩ := a
    cases outputs <;> simp [wellFormedReply, openatArgs]
  have taken := takeReply_begun (a := a) (new := new) fds idle loose
  have judged : orRefusal (takeReply i (some t) new) a y = takeReply i (some t) new a y := by
    rw [orRefusal, taken]
    cases e : isErrno a.result
    · have never : ¬ (fun b => y.refuses b.result && b.outputs.all (·.isEmpty)) a = true := by
        simp [State.refuses, isRefusal, e]
      rw [admitIf, if_neg never, Option.or_none]
    · rfl
  rw [Option.bind_eq_some_iff]
  simp only [admitIf_some, formed]
  constructor
  · rintro ⟨_, ⟨⟨none', fits⟩, rfl⟩, h⟩
    rw [judged, taken] at h
    refine ⟨none', ?_⟩
    split at h
    · exact .inl ⟨‹_›, (Option.some.inj h).symm⟩
    · split at h
      · rename_i fine possible
        exact .inr ⟨Bool.eq_false_iff.2 fine, possible.1, possible.2, (Option.some.inj h).symm⟩
      · exact nomatch h
  · rintro ⟨none', ⟨error, rfl⟩ | ⟨fine, small, new, rfl⟩⟩
    · exact ⟨y, ⟨⟨none', .inl error⟩, rfl⟩, by rw [judged, taken, if_pos error]⟩
    · exact ⟨y, ⟨⟨none', .inr small⟩, rfl⟩, by
        rw [judged, taken, if_neg (Bool.eq_false_iff.1 fine), if_pos ⟨small, new⟩]⟩

end

/-! ## From the call to the table after it -/

/-- What the world is asked. -/
def openatRequest (name : List Byte) : Request :=
  .syscall .openat [.value AT_FDCWD, .input name, .value 0#64, .value 0#64] false

/-- The table does not matter on the way back. -/
theorem Ready.onTable {x : State} {i : Nat} (r : Ready x i) (t : Option FdTable) :
    Ready { x with fds := t } i := { r with }

/-- The table after the reply `a`, if it was `t` before the call: an error leaves it, and a new number
is a file opened by name, for reading. -/
def Took (t : FdTable) (a : SyscallReply) (u : FdTable) : Prop :=
  isErrno a.result = true ∧ u = t ∨
    isErrno a.result = false ∧ a.result.toNat < 2 ^ 31 ∧ t.slots.get a.result.toNat ≠ .live ∧
      ∃ file : FdInfo, file.kind = some .named ∧ file.access = some O_RDONLY ∧
        u = gained a.result.toNat file t

/-- The view after the reply. -/
def opened (v : View interface State) (i : Nat) (name : List Byte) (a : SyscallReply) (t : FdTable) :
    View interface State :=
  { answered v i (openatRequest name) a with kernel := { v.kernel with fds := some t } }

section
universe w
variable {ω : Type} {f : Footprint} {W : World interface ω} {args : List (List UInt8)} {waits : Prop}
  {i : Nat} {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {S : Scope} {descriptors : List Nat} {t : FdTable} {name : List UInt8} {start : U64}

/-- **`openat` of a name that the process can read**, from the current directory and for reading. -/
theorem openat_wp (honest : Honest W i descriptors waits)
    (rdi : Param.int.truncate (u.gpr.get .rdi) = AT_FDCWD) (rsi : u.gpr.get .rsi = start)
    (rdx : u.gpr.get .rdx = 0#64) (some' : start ≠ 0#64) (r : Ready v.kernel i)
    (loose : v.kernel.lowestFds = false ∧ v.kernel.fdLimit = none ∧ v.kernel.keepsIds = false)
    (fds : v.kernel.fds = some t) (table : Table descriptors none t) (nonzero : 0 ∉ name)
    (held : ∀ j b, (name.map (·.toBitVec) ++ [0#8])[j]? = some b →
      PointsTo v.kernel.space f v.mem .read (start + BitVec.ofNat 64 j).toNat [b])
    (post : ∀ a after pending, Took t a after →
      Ready (holding (opened v i (cutName name) a after) pending).kernel i →
        Resumed Q (returned u a.result) (holding (opened v i (cutName name) a after) pending)) :
    KernelProgWp f S.linux W (goal.{w} args waits) i Q
      ((toWord (doSyscall .any S i u .openat)).bind (syscallReturn i u)) [] v := by
  have ⟨a, found, _⟩ := (held 0 _ (List.getElem?_eq_getElem (by simp))).head
  rw [BitVec.add_zero] at found
  have ⟨registers, words, call⟩ := openat_eq (S := S) (i := i) rdi rsi rdx
  rw [call]
  refine toWord_wp (openat_perform words some' (Option.isSome_of_eq_some found) ?_)
  have ⟨refusals, call⟩ := openat_invoke (i := i) (x := v.kernel)
    (allowed := openatRow.result.allows [AT_FDCWD, start, 0#64, 0#64])
    (k := syscallReturn i u) some' loose.1 loose.2.2
  rw [call]
  refine pinString_wp (bytes := name.map (·.toBitVec)) (fun member => ?_) held nofun fun pins reads => ?_
  · have ⟨c, member, zero⟩ := List.mem_map.1 member
    exact nonzero ((UInt8.toBitVec_inj.1 zero : c = 0) ▸ member)
  show KernelProgWp _ _ _ _ _ _ _ (pins.filter _) v
  rw [List.filter_eq_nil_iff.2 fun pin member => by simp [reads pin member],
    show ([] : List Byte).reverse ++ (name.map (·.toBitVec)).take PATH_MAX = cutName name by
      simp [cutName, List.map_take]]
  refine openat_sends r rfl fun otherwise => ?_
  have busy : onFds (FdTable.begin i .returns 1) v.kernel = { v.kernel with fds := some (begun i t) } := by
    simp only [onFds, fds, Option.map_some, begin_idle table.idle.1]
  have takes := fun a x => openat_takes (x := x) (a := a) (name := cutName name) (start := start)
    (refusals := refusals) (y := { v.kernel with fds := some (begun i t) })
    (new := newFd (leadingWord [AT_FDCWD, start, 0#64, 0#64] (openatArgs (cutName name))) (.opened 2)
      (.ifFlag 2 O_CLOEXEC)) rfl table.idle ⟨loose.1, loose.2.1⟩
  have took : ∀ a x, _ → ∃ after, Took t a after ∧ a.outputs = [] ∧
      x = { v.kernel with fds := some after } := fun a x h => by
    rcases (takes a x).1 h with ⟨none', ⟨error, rfl⟩ | ⟨fine, small, new, rfl⟩⟩
    · exact ⟨t, .inl ⟨error, rfl⟩, none', rfl⟩
    · exact ⟨_, .inr ⟨fine, small, new, _, rfl, congrArg some (by decide : accessOf 0#64 = O_RDONLY),
        rfl⟩, none', rfl⟩
  rw [fds]
  refine honest.ask_wp (.openat (cutName name)) (pins := []) ⟨rfl, switchTo_kept rfl rfl rfl⟩ r.calm
    (fun a shape => ?_) (fun a x h => ?_) fun a x h => ?_
  · rw [busy]
    cases error : isErrno a.result
    · have ⟨small, other⟩ := shape.2.resolve_left (Bool.eq_false_iff.1 error)
      exact ⟨_, (takes a _).2 ⟨shape.1, .inr ⟨error, small, fun live => other (table.only rfl _ live),
        rfl⟩⟩⟩
    · exact ⟨_, (takes a _).2 ⟨shape.1, .inl ⟨error, rfl⟩⟩⟩
  · rw [busy] at h
    obtain ⟨after, -, -, rfl⟩ := took a x h
    exact ⟨rfl, switchTo_kept rfl rfl rfl⟩
  · rw [busy] at h
    obtain ⟨after, took, none', rfl⟩ := took a x h
    have ready := r.onTable (some after)
    show KernelProgWp _ _ _ _ _ _ ((forM (raiseOnSelf i none)
      (a.signal.filter (openatRow.mayRaise [])).toList).bind fun _ => syscallReturn i u a.result) []
        (opened v i (cutName name) a after)
    cases found : a.signal.filter (openatRow.mayRaise []) with
    | none => exact finish_wp ready rfl (post a after v.kernel.pending took ready)
    | some number =>
      have ⟨_, fatal⟩ := Option.filter_eq_some_iff.1 found
      exact incur_wp ready rfl (.inr (by simpa [Signature.mayRaise, Raise.allows] using fatal)) trivial
        fun pending => post a after pending took
end

/-! ## Doppio's `openat` -/

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {args : List (List UInt8)}
  {waits : Prop} {code : List (Nat × List Byte)} {subset : InstrSet} {config : UserConfig}
  {scope : Scope} {W : World interface ω} {side : Side} {v : View interface State}
universe w

/-- An error changes nothing but the trace. -/
theorem Linked.unopened (l : Linked B none v) {t : FdTable} (fds : v.kernel.fds = some t)
    {name : List Byte} {a : SyscallReply} (error : isErrno a.result = true) :
    Linked B none (opened v B.thread name a t) :=
  { l with
    table := let ⟨u, held, table⟩ := l.table; ⟨t, rfl, Option.some.inj (held.symm.trans fds) ▸ table⟩
    record := by
      show handed ((v.trace ++ [_]) ++ [_]) = _
      rw [handed_note, handed_note, l.record]
      show (if isErrno a.result = true then none else _) = _
      rw [if_pos error]
      rfl }

/-- A new descriptor starts the record of the input. -/
theorem Linked.opened (l : Linked B none v) {t : FdTable} (fds : v.kernel.fds = some t)
    {name : List UInt8} {a : SyscallReply} {file : FdInfo} (fine : isErrno a.result = false)
    (small : a.result.toNat < 2 ^ 31) (new : t.slots.get a.result.toNat ≠ .live)
    (kind : file.kind = some .named) (access : file.access = some O_RDONLY) :
    Linked B (some ⟨name, a.result, .empty, false⟩)
      (opened v B.thread (cutName name) a (gained a.result.toNat file t)) :=
  { l with
    table := let ⟨u, held, table⟩ := l.table
      ⟨_, rfl, (Option.some.inj (held.symm.trans fds) ▸ table).gained small new kind access⟩
    record := by
      show handed ((v.trace ++ [_]) ++ [_]) = _
      rw [handed_note, handed_note, l.record]
      show (if isErrno a.result = true then none else _) = _
      rw [if_neg (Bool.eq_false_iff.1 fine)]
      rfl }

/-- **Rattle's Linux answers `openat` as Doppio's contract admits.** -/
theorem answers_openat (honest : Honest W B.thread B.descriptors waits) :
    Answers (surroundings.{w} B args waits code subset config scope W) f args p0 side .openat := by
  intro p u v next mid _ number _ _ outcome here w rcx r11 plain entry
  obtain ⟨input, dir, flags, name, ⟨held, nonzero, _⟩, fails, opens⟩ := outcome
  have l : Linked B none v := input ▸ here.link
  have quiet : Quiet v.kernel B.thread := here.quiet
  have r := l.ready quiet
  have rax : w.gpr.get .rax = p.m.data.regs.rax.toBitVec := here.reg entry .rax
  have rdi : w.gpr.get .rdi = p.m.data.regs.rdi.toBitVec := here.reg entry .rdi
  have rsi : w.gpr.get .rsi = p.m.data.regs.rsi.toBitVec := here.reg entry .rsi
  have rdx : w.gpr.get .rdx = 0#64 := (here.reg entry .rdx).trans flags
  have cwd : Param.int.truncate (w.gpr.get .rdi) = AT_FDCWD := by
    rw [rdi, show p.m.data.regs.rdi.toBitVec = -100#64 from BitVec.eq_of_toInt_eq dir]
    rfl
  obtain ⟨t, fds, table⟩ := l.table
  /- The name. -/
  have ⟨s, space, stable, mem⟩ := here.memory
  have there : ∀ j b, (name.map (·.toBitVec) ++ [0#8])[j]? = some b →
      PointsTo v.kernel.space (rights B.pages.space) v.mem .read
        (p.m.data.regs.rsi.toBitVec + BitVec.ofNat 64 j).toNat [b] := by
    intro j b at_j
    have e : name.map (·.toBitVec) ++ [0#8] = (name ++ [(0 : UInt8)]).map (·.toBitVec) := by simp
    rw [e, List.getElem?_map] at at_j
    obtain ⟨c, there, rfl⟩ := Option.map_eq_some_iff.1 at_j
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 there
    have ⟨a, found, _, value⟩ := mem.read _ _ (held j inside)
    exact .cons (space ▸ found) value trivial .nil
  have some' : p.m.data.regs.rsi.toBitVec ≠ 0#64 := by
    have ⟨a, found, _⟩ := (there 0 _ (List.getElem?_eq_getElem (by simp))).head
    intro zero
    have := (l.reach found).2.1
    rw [zero] at this
    exact absurd this (by decide)
  refine call_wp (c := .openat) nofun number rax l.passes ?_
  refine openat_wp honest cwd rsi rdx some' r l.loose fds table nonzero there
    fun a after pending took ready => ?_
  rcases took with ⟨error, rfl⟩ | ⟨fine, small, new, file, kind, access, rfl⟩
  · refine here.same plain entry (fails a.result ?_) ready.toQuiet rfl rfl
      ((l.unopened fds error).holding pending)
    have high : 2 ^ 64 - MAX_ERRNO ≤ a.result.toNat := leb_iff.1 error
    exact BitVec.msb_eq_true_iff_two_mul_ge.2 (by
      unfold MAX_ERRNO Bits.toNat at high
      omega)
  · refine here.same plain entry (opens a.result ?_) ready.toQuiet rfl rfl
      ((l.opened fds fine small new kind access).holding pending)
    exact BitVec.msb_eq_false_iff_two_mul_lt.2 (by unfold Bits.toNat at small; omega)
end
end Agree
