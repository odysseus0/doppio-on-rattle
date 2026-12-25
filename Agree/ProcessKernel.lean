-- The lemmas under "From Rattle's proof of its demo" are Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import Agree.ProcessDoppio
public import Doppio.Headline.Statement
public import X86Demo.Output

/-!
# What Doppio's process and Rattle's kernel keep between two system calls

`Linked` is the invariant on the kernel's state, the memory and the trace. `surroundings` is the
concrete `Around` for Doppio, `goal` says how the run may end, and `Honest` is all that is assumed
of the world. The rest are rules for running one system call from `Here` back to `Here`.
`docs/kernel.md` says which call needs which field.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Sem X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel)

/-! ## From Rattle's proof of its demo -/

section
variable {space : AddressSpace} {kind : AccessKind} {la : Nat} {a : PAddr}

/-- A byte that can be executed but not written. -/
def IsCode (space : AddressSpace) (a : PAddr) : Prop :=
  (∃ la, space.lookup .execute la = some a) ∧ ∀ la, space.lookup .write la ≠ some a

/-- The rights of a thread that is alone. -/
def rights (space : AddressSpace) : Footprint where
  stable _ := True
  writable a := ¬ IsCode space a
  code := IsCode space

theorem rights_valid : (rights space).Valid := fun _ code => ⟨trivial, fun other => other code⟩

theorem mapping_of (found : space.lookup kind la = some a) :
    ∃ m, space.get (la / pageBytes) = some m ∧ m.allows kind = true ∧
      m.frame * pageBytes + la % pageBytes = a :=
  have ⟨m, mapped, e⟩ := Option.map_eq_some_iff.1 found
  have ⟨mapped, allowed⟩ := Option.filter_eq_some_iff.1 mapped
  ⟨m, mapped, allowed, e⟩

theorem lookup_of {m : Mapping} (mapped : space.get (la / pageBytes) = some m)
    (allowed : m.allows kind = true) :
    space.lookup kind la = some (m.frame * pageBytes + la % pageBytes) := by
  rw [AddressSpace.lookup, mapped, Option.filter_some, if_pos allowed]
  rfl
end

/-! ## The record of the input, read off the trace -/

/-- What the replies to `openat` and `read` have handed over: the name in the request, the number of
the file, the bytes, and whether the last `read` gave none. -/
structure Handed where
  name : List Byte
  fd : U64
  bytes : List Byte
  ended : Bool

def Handed.next : Option Handed → Event interface → Option Handed
  | h, .reply _ (.syscall .openat (_ :: .input name :: _) _) a =>
    if isErrno a.result then h else some ⟨name, a.result, [], false⟩
  | some h, .reply _ (.syscall .read _ _) a =>
    if isErrno a.result then some h
    else
      let got := (a.outputs.headD []).take a.result.toNat
      some { h with bytes := h.bytes ++ got, ended := got.isEmpty }
  | h, _ => h

def handed (trace : List (Event interface)) : Option Handed := trace.foldl Handed.next none

/-- A request shows at most the first `PATH_MAX` bytes of a name. -/
def cutName (name : List UInt8) : List Byte := (name.take PATH_MAX).map (·.toBitVec)

/-- Doppio's record of the input, as the trace shows it. -/
def shown (i : Input) : Handed := ⟨cutName i.name, i.fd, i.bytes.data.toList.map (·.toBitVec), i.ended⟩

theorem handed_note (trace : List (Event interface)) (e : Event interface) :
    handed (trace ++ [e]) = Handed.next (handed trace) e := by
  simp [handed, List.foldl_append]

/-! ## The goal -/

section
open ConLeche ConLecheX86.Start
open ConLeche.Frontend (parseChunks)
universe w

/-- What Doppio's `Soundness` says of the input of a run that ends with status 0. -/
def Checked (args : List (List UInt8)) (i : Input) : Prop :=
  fileArg (args.drop 1) = some i.name ∧ i.ended = true ∧
    ∃ r, parseChunks [i.bytes] = .ok r ∧
      (∃ pre env, Frontend.builtinPreludeE = .ok pre ∧
        checkDeclsPure .verified (pureOps .verified) natOpPinSets
          (Frontend.preparePrelude pre r.decls).toList = .ok env) ∧
      ∀ (V : Type w) [SetTheory V],
        (∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)) ∧
        ∀ c ∈ constantsOf r.decls.toList,
          c.type ≠ .const falseName [] ∧ c.type ≠ .const emptyName []

/-- **How the run may end.** A signal may end it. If it exits with status 0, then the replies in the
trace handed over the bytes of an input that Doppio's `Soundness` accepts. `waits` says whether the
process may wait forever for a reply. -/
def goal (args : List (List UInt8)) (waits : Prop) : TraceSpec interface where
  allowed _ := True
  post trace
    | .exited status => status = 0#8 →
      ∃ i, handed trace = some (shown i) ∧ Checked.{w} args i
    | .killed _ => True
    | .replaced _ => False
  mayWait := waits

/-- The conclusion of `Soundness` for a run that ends in `q`. -/
def Sound (args : List (List UInt8)) (q : Proc) (status : Nat) : Prop :=
  status < 256 ∧ (status = 0 → ∃ i, q.input = some i ∧ Checked.{w} args i)

theorem sound_ends {f : Doppio.File} {digest : Nat} (sound : Doppio.Soundness.{w} f digest)
    {args : List (List UInt8)} {p : Proc} (entry : Doppio.Entry f args p) :
    Eventually (Doppio.step f) (fun q => ∃ status, Doppio.Exits f q status ∧ Sound.{w} args q status)
      p := by
  have run := sound.2.2 args p entry
  clear entry sound
  induction run with
  | done q here =>
    obtain ⟨status, exits, means⟩ := here
    refine .done q ⟨status, exits, ?_, fun zero => ?_⟩
    · obtain ⟨-, -, rfl⟩ := exits
      exact Nat.mod_lt _ (by decide)
    · obtain ⟨name, fd, b, file, input, rest⟩ := means zero
      exact ⟨_, input, file, rfl, rest⟩
  | step q mid now _ ih => exact .step q mid now ih
end

/-! ## The invariant -/

/-- **What stays as the loader left it.** `pages` are the pages mapped at the start, `frames` is more
than any frame that they, the stack or the loader use. -/
structure Base (f : Doppio.File) (p0 : Proc) where
  thread : Nat
  pages : PageMap
  frames : Nat
  stack : PageRange
  vdso : PageRange
  descriptors : List Nat
  below : ∀ p m, pages.get p = some m → m.frame < frames
  apart : pages.space.Apart
  /-- The start state of Doppio's model holds every byte that the process can read. -/
  whole : ∀ (la : BitVec 64), (pages.space.lookup .read la.toNat).isSome → la ∈ p0.m.data.dmem
  image : ∀ la, f.image la → la < 2 ^ 47 ∧ (pages.space.lookup .read la).isSome
  stackMapped : ∀ p, stack.contains p → (pages.get p).isSome
  vdsoMapped : ∀ p, vdso.contains p → (pages.get p).isSome
  output : 1 ∈ descriptors ∧ 2 ∈ descriptors

/-- The calls of the process, but for `exit_group`. -/
def doppioCalls : List Sysno := [.openat, .read, .mmap, .madvise, .write]

/-- **The table of descriptors.** No call is under way. Before the file is opened, only what was open
at the start may be `live`. Nothing is known of the files behind 1 and 2. -/
structure Table (descriptors : List Nat) (input : Option Input) (t : FdTable) : Prop where
  idle : t.calls = [] ∧ t.reused = []
  only : input = none → ∀ n, t.slots.get n = .live → n ∈ descriptors
  output : ∀ n, n = 1 ∨ n = 2 → t.slots.get n = .live ∧ (t.files.info.get n).kind = none ∧
    (t.files.info.get n).access = none
  /-- The file is one that `openat` opened for reading. -/
  input : ∀ i, input = some i → i.fd.toNat < 2 ^ 31 ∧ t.slots.get i.fd.toNat = .live ∧
    (t.files.info.get i.fd.toNat).kind = some .named ∧
    (t.files.info.get i.fd.toNat).access = some O_RDONLY

/-- A page that `mmap` gave the process. -/
def IsNew (frames : Nat) (m : UserPage) : Prop :=
  m = ⟨m.frame, true, true, false, .normal⟩ ∧ frames ≤ m.frame

variable {f : Doppio.File} {p0 : Proc}

/-- **The invariant**: what is true of the kernel's state, the memory and the trace whenever the
process runs its own code. -/
structure Linked (B : Base f p0) (input : Option Input) (v : View interface State) : Prop where
  /- Calls and signals. -/
  passes : ∀ c ∈ doppioCalls, (v.kernel.task B.thread).seccomp.Passes c
  noHandlers : ∀ n, v.kernel.disposition n ≠ .handle
  unwoken : v.kernel.spuriouslyWoken = []
  /- Descriptors. -/
  loose : v.kernel.lowestFds = false ∧ v.kernel.fdLimit = none ∧ v.kernel.keepsIds = false
  table : ∃ t, v.kernel.fds = some t ∧ Table B.descriptors input t
  /- The address space: no call is changing it, and it has no files, seals or locks. -/
  calm : v.kernel.remapping = [] ∧ v.kernel.maybeMapped = [] ∧ v.kernel.expectedFaults = [] ∧
    v.kernel.seeds = []
  private' : v.kernel.files = [] ∧ ∀ a, v.kernel.shared.get a = false
  unlocked : v.kernel.locksNew = false ∧ (∀ p, v.kernel.locked.get p = false) ∧
    ∀ p, v.kernel.sealed.get p = false
  /- Pages and frames. -/
  used : ∀ p m, v.kernel.pages.get p = some m → 0 < p ∧ p + 1 < userPages ∧
    m.frame < v.kernel.nextFrame
  kept : ∀ p m, B.pages.get p = some m → v.kernel.pages.get p = some m
  new : ∀ p m, v.kernel.pages.get p = some m → B.pages.get p = none → IsNew B.frames m
  grown : B.frames ≤ v.kernel.nextFrame
  loaded : (∀ r ∈ v.kernel.immovable, r.stop ≤ B.frames) ∧
    v.kernel.initialFrames.stop ≤ B.frames ∧ ∀ r ∈ v.kernel.stack.frames, r.stop ≤ B.frames
  places : v.kernel.stack.pages = B.stack ∧ v.kernel.vdso = B.vdso
  zeros : ∀ a, v.kernel.nextFrame * pageBytes ≤ a → v.mem.get a = 0#8
  /- What has happened. -/
  record : handed v.trace = input.map shown

/-! ## What follows from it -/

section
variable {B : Base f p0} {input : Option Input} {v : View interface State} {kind : AccessKind}
  {la a : Nat}

/-- The page behind an address. -/
theorem held_of {x : State} (found : x.space.lookup kind la = some a) :
    ∃ m, x.pages.get (la / pageBytes) = some m ∧ m.promised.allows kind = true ∧
      m.frame * pageBytes + la % pageBytes = a := by
  have ⟨m, mapped, allowed, e⟩ := mapping_of found
  obtain ⟨y, held, rfl⟩ := Option.map_eq_some_iff.1 mapped
  exact ⟨y, held, allowed, e⟩

theorem lookup_held {x : State} {m : UserPage} (mapped : x.pages.get (la / pageBytes) = some m)
    (allowed : m.promised.allows kind = true) :
    x.space.lookup kind la = some (m.frame * pageBytes + la % pageBytes) :=
  have mapped : x.space.get (la / pageBytes) = some m.promised :=
    (congrArg (Option.map UserPage.promised) mapped : _)
  lookup_of (m := m.promised) mapped allowed

/-- What the process can reach lies below the unused frames, in user memory. -/
theorem Linked.reach (l : Linked B input v) (found : v.kernel.space.lookup kind la = some a) :
    a < v.kernel.nextFrame * pageBytes ∧ pageBytes ≤ la ∧ la + pageBytes < 2 ^ 47 := by
  have ⟨m, mapped, _, e⟩ := held_of found
  have ⟨low, high, below⟩ := l.used _ m mapped
  unfold pageBytes userPages at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Instructions keep the invariant**: they change only bytes that have an address, and unused
frames have none. -/
theorem Linked.mem {m : Contents} (l : Linked B input v)
    (same : ∀ a, (∀ kind la, v.kernel.space.lookup kind la ≠ some a) → m.get a = v.mem.get a) :
    Linked B input { v with mem := m } :=
  { l with
    zeros := fun a high => (same a fun kind la found =>
      Nat.not_lt.2 high (l.reach found).1).trans (l.zeros a high) }

/-- A lookup in the space of the start still holds. -/
theorem Linked.still (l : Linked B input v) (found : B.pages.space.lookup kind la = some a) :
    v.kernel.space.lookup kind la = some a ∧ a < B.frames * pageBytes := by
  have ⟨m, mapped, allowed, e⟩ := mapping_of found
  obtain ⟨y, held, rfl⟩ := Option.map_eq_some_iff.1 mapped
  refine ⟨e ▸ lookup_held (l.kept _ y held) allowed, ?_⟩
  have := B.below _ y held
  have : y.promised.frame = y.frame := rfl
  unfold pageBytes at *
  omega

/-- A byte from a new frame may be written: it is no code. -/
theorem Base.writable (B : Base f p0) (high : B.frames * pageBytes ≤ a) :
    (rights B.pages.space).writable a := by
  rintro ⟨⟨la, found⟩, -⟩
  have ⟨m, mapped, _, e⟩ := mapping_of found
  obtain ⟨y, held, rfl⟩ := Option.map_eq_some_iff.1 mapped
  have := B.below _ y held
  have : y.promised.frame = y.frame := rfl
  unfold pageBytes at *
  omega

/-- **What the process mapped itself.** A byte that it can read and that was not there at the start
is in a new page. -/
theorem Linked.own (l : Linked B input v) {la : BitVec 64}
    (found : v.kernel.space.lookup .read la.toNat = some a) (own : Doppio.Own p0 la.toNat) :
    ∃ m, v.kernel.pages.get (la.toNat / pageBytes) = some m ∧
      B.pages.get (la.toNat / pageBytes) = none ∧ IsNew B.frames m ∧
      a = m.frame * pageBytes + la.toNat % pageBytes := by
  have ⟨m, mapped, allowed, e⟩ := held_of found
  have absent : B.pages.get (la.toNat / pageBytes) = none := by
    cases h : B.pages.get (la.toNat / pageBytes) with
    | none => rfl
    | some y =>
      cases (l.kept _ y h).symm.trans mapped
      have there := B.whole la (Option.isSome_iff_exists.2
        ⟨_, lookup_of (space := B.pages.space) (congrArg (Option.map _) h) allowed⟩)
      exact absurd (by rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]) own
  exact ⟨m, mapped, absent, l.new _ m mapped absent, e.symm⟩

/-- Every page of the program's image is there to read. -/
theorem Linked.image (l : Linked B input v) (h : f.image la) :
    ∃ a, v.kernel.space.lookup .read la = some a := by
  have ⟨a, found⟩ := Option.isSome_iff_exists.1 (B.image la h).2
  exact ⟨a, (l.still found).1⟩

/-- A page that is not mapped is surely free. -/
theorem Linked.free (l : Linked B input v) {p : Nat} (none : v.kernel.pages.get p = none)
    (low : p < maxPages) : v.kernel.surelyFree p = true := by
  have out : v.kernel.stack.pages.contains p = false := by
    rw [l.places.1]
    refine Bool.eq_false_iff.2 fun yes => ?_
    have ⟨m, held⟩ := Option.isSome_iff_exists.1 (B.stackMapped p yes)
    exact absurd ((l.kept p m held).symm.trans none) nofun
  simp [MmState.surelyFree, MmState.surelyUnmapped, none, l.calm.1, l.calm.2.1, ltb_iff.2 low, out]

/-- A new page is anonymous, not stack and not loaded. -/
theorem Linked.anonymous (l : Linked B input v) {p : Nat} {m : UserPage}
    (mapped : v.kernel.pages.get p = some m) (new : IsNew B.frames m) :
    v.kernel.anonymousAt p = true ∧ v.kernel.isStack p = false ∧ v.kernel.asLoaded p = false := by
  have out : ∀ r : FrameRange, r.stop ≤ B.frames → r.contains m.frame = false := by
    intro r high
    have := new.2
    refine Bool.eq_false_iff.2 fun yes => ?_
    have := ltb_iff.1 (Bool.and_eq_true_iff.1 yes).2
    omega
  have fixed : v.kernel.isImmovable m.frame = false := by
    refine Bool.or_eq_false_iff.2 ⟨l.private'.2 _, List.any_eq_false.2 fun r member => ?_⟩
    simp [out r (l.loaded.1 r member)]
  have first := out _ l.loaded.2.1
  have gained : v.kernel.loadedOrGained m.frame = false := by
    refine List.any_eq_false.2 fun r member => ?_
    rcases List.mem_cons.1 member with rfl | member
    · simp [first]
    · simp [out r (l.loaded.2.2 r member)]
  simp [MmState.anonymousAt, MmState.isStack, MmState.asLoaded, mapped, fixed, first, gained]
end

/-! ## The surroundings of Doppio's process -/

section
variable {ω : Type}
universe w

/-- **The concrete `Around` for Doppio.** The process has the rights of a thread that is alone: it
may write all but the code that the loader mapped, and nobody else changes its memory. -/
def surroundings (B : Base f p0) (args : List (List UInt8)) (waits : Prop)
    (code : List (Nat × List Byte)) (subset : InstrSet) (config : UserConfig) (scope : Scope)
    (W : World interface ω) : Around ω where
  subset := subset
  config := config
  footprint := rights B.pages.space
  scope := scope
  world := W
  goal := goal.{w} args waits
  thread := B.thread
  code := code
  link := Linked B
  link_mem := Linked.mem

/-- **The end of a run**: what `doppio_carried` asks as `accepts`. -/
theorem goal_accepts {B : Base f p0} {args : List (List UInt8)} {waits : Prop}
    {q : Proc} {status : Nat} {v : View interface State} (sound : Sound.{w} args q status)
    (link : Linked B q.input v) :
    (goal.{w} args waits).post v.trace (.exited (BitVec.ofNat 8 status)) := by
  intro zero
  have e : status = 0 := by
    have := congrArg BitVec.toNat zero
    have := sound.1
    simp only [BitVec.toNat_ofNat] at *
    omega
  have ⟨i, input, checked⟩ := sound.2 e
  exact ⟨i, by rw [link.record, input]; rfl, checked⟩
end

/-! ## What is assumed of the world -/

/-- The requests of the process: `openat` by a name from the current directory, `read` and `write`.
The other calls ask the world nothing. -/
inductive Asks : Request → Prop
  | openat (name : List Byte) :
    Asks (.syscall .openat [.value AT_FDCWD, .input name, .value 0#64, .value 0#64] false)
  | read (fd size : U64) :
    Asks (.syscall .read [.value fd, .output size.toNat, .value size] false)
  | write (fd size : U64) (bytes : List Byte) :
    Asks (.syscall .write [.value fd, .input bytes, .value size] false)

/-- The shape of a reply, as the manual page of the call gives it: an error, or a new number, or no
more bytes than were asked for. -/
def Shaped (descriptors : List Nat) : (q : Request) → q.Reply → Prop
  | .syscall .openat _ _, a => a.outputs = [] ∧
    (isErrno a.result = true ∨ (a.result.toNat < 2 ^ 31 ∧ a.result.toNat ∉ descriptors))
  | .syscall .read [_, .output size, _] _, a => ∃ bytes, a.outputs = [bytes] ∧ bytes.length ≤ size ∧
    (isErrno a.result = true ∨ a.result.toNat ≤ bytes.length)
  | .syscall .write [_, .input bytes, _] _, a => a.outputs = [] ∧
    (isErrno a.result = true ∨ a.result.toNat ≤ bytes.length)
  | _, _ => True

/-- **All that is assumed of the world.** Nothing is assumed of the bytes that `read` returns: the
goal speaks of the bytes that the replies handed over. -/
structure Honest {ω : Type} (W : World interface ω) (thread : Nat) (descriptors : List Nat)
    (waits : Prop) : Prop where
  /-- No act from outside: no signal, tracer or other process reaches the process. -/
  passive : W.Passive
  /-- The world covers the three calls. If the process may not wait forever, a reply comes. -/
  covers : ∀ trace w q, W.Reachable (trace ++ [.request thread q]) w → Asks q →
    W.describes w thread q = true ∧ (waits ∨ W.willReply w thread q = true)
  /-- If a reply is sure to come, one of the right shape may come. Replies of another shape are not
  excluded: Rattle's kernel never takes them. -/
  offers : ∀ trace w q, W.Reachable (trace ++ [.request thread q]) w → Asks q →
    W.willReply w thread q = true → ∃ a w', Shaped descriptors q a ∧ W.Replies w thread q a w'

/-- Such worlds exist: this one gives any reply of the right shape. -/
theorem honest_world (thread : Nat) (descriptors : List Nat) (waits : Prop) :
    ∃ W : World interface Unit, Honest W thread descriptors waits := by
  refine ⟨World.ofReplies () (fun _ _ q a _ => Shaped descriptors q a) fun _ => true,
    ⟨fun _ _ _ _ => id, nofun⟩, fun _ _ _ _ _ => ⟨rfl, .inr rfl⟩, fun _ _ _ _ asks _ => ?_⟩
  cases asks with
  | openat => exact ⟨⟨negErrno 2, [], none⟩, (), ⟨rfl, .inl rfl⟩, rfl, .inl rfl⟩
  | read => exact ⟨⟨negErrno 5, [[]], none⟩, (), ⟨[], rfl, Nat.zero_le _, .inl rfl⟩,
      [], rfl, Nat.zero_le _, .inl rfl⟩
  | write => exact ⟨⟨negErrno 5, [], none⟩, (), ⟨rfl, .inl rfl⟩, rfl, .inl rfl⟩

/-! ## What is needed of Doppio's run -/

/-- **What two calls need besides Doppio's contract and `kernelTouch`**, as `Side.calls`. Rattle
leaves a `write` of no bytes undefined if its address is not a user address, and `MADV_DONTNEED`
(advice 4) if the range meets the pages of the vDSO, which are mapped without rights. Doppio's code
does neither, and its proof knows both facts. -/
def CallFacts : OsCall → MachineData → Prop
  | .write, t => 0 < t.regs.rdx.toNat
  | .madvise, t => t.regs.rdx.toBitVec = 4#64 →
    ConLecheX86.Start.Mapped t.dmem t.regs.rdi.toBitVec (ConLecheX86.Start.pageUp t.regs.rsi.toNat)
  | _, _ => True

end Agree
