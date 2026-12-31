module

public import Agree.Process.Madvise
public import Agree.Process.Pages

/-!
# `mmap`

Doppio asks for new private pages that hold zeros, at a place that Linux chooses. Rattle's kernel
refuses, and then nothing changes, or gives pages that were not mapped (`Placed.free`), each with a
frame that was not in use. Such frames hold zeros (`Linked.zeros`). `Linked.outside` says that pages
that are not mapped lie outside all that was mapped at the start, so outside the vDSO and the stack.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel pageUp Fresh)

/-! ## Following the code of `mmap`

While the call is under way, its thread is on the list `remapping`, and `leaveList` takes it off. -/

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat} {S : Scope}
  {v y : View interface State} {r : List (U64 × PageRange)} {n : Nat} {cause : SyscallArgs}
  {size fd : U64} {α : Type}

/-- **What `mmap` leaves**, with the answer `a`: nothing has changed and `a` is an error, or it is
the address of `n` new pages. -/
def Mmapped (B : Base f p0) (input : Option Input) (v : View interface State) (n : Nat) (a : U64)
    (y : View interface State) : Prop :=
  (2 ^ 64 - 4096 < BitVec.toNat a ∧ Slight B input v y) ∨
    ∃ q, a = q.address ∧ q.count = n ∧ Placed B input v q y

/-- The end of `remapping`. -/
abbrev leaveList (i : Nat) (x : State) : State :=
  { x with remapping := x.remapping.filter (·.1 != (x.task i).tid) }

/-- As `Mmapped`, once the thread is off the list. -/
def Unlisted (B : Base f p0) (input : Option Input) (v : View interface State) (n i : Nat) (a : U64)
    (y : View interface State) : Prop :=
  Undisturbed y.kernel ∧ Mmapped B input v n a { y with kernel := leaveList i y.kernel }

/-- `v` with another list `remapping`. -/
def doubted (v : View interface State) (r : List (U64 × PageRange)) : View interface State :=
  { v with kernel := onMm (fun x => { x with remapping := r }) v.kernel }

variable (fp W goal i S) in
/-- The code runs to the end, and `R` holds then of the word that the program gets. -/
abbrev Yields (R : U64 → View interface State → Prop) (c : M U64) (v : View interface State) : Prop :=
  Runs fp W goal i S Undisturbed c v R fun error y => R (negErrno error) y

theorem errors_small {error : Errno} (known : error ∈ [EINVAL, EPERM, EACCES, ENOMEM, EAGAIN]) :
    2 ^ 64 - 4096 < BitVec.toNat (negErrno error) := by
  have : ∀ e ∈ [EINVAL, EPERM, EACCES, ENOMEM, EAGAIN], 2 ^ 64 - 4096 < BitVec.toNat (negErrno e) := by
    decide
  exact this error known

theorem Runs.modifyState {I : State → Prop} {P : α → View interface State → Prop}
    {E : Errno → View interface State → Prop} {g : State → State} {k : Unit → M α}
    (calm : I (g v.kernel)) (others : (g v.kernel).otherSpaces = v.kernel.otherSpaces ∧
      (g v.kernel).sharers = v.kernel.sharers ∧ (g v.kernel).threads = v.kernel.threads)
    (rest : Runs fp W goal i S I (k ()) { v with kernel := g v.kernel } P E) :
    Runs fp W goal i S I ((Linux.modifyState g).bind k) v P E :=
  ⟨rfl, ⟨rfl, switchTo_kept others.2.1 others.1 others.2.2⟩, calm, rest⟩

theorem Runs.failAmong {I : State → Prop} {P : α → View interface State → Prop}
    {E : Errno → View interface State → Prop} {usual : Errno} {others : List Errno} (calm : I v.kernel)
    (fails : ∀ error ∈ usual :: others, E error v) :
    Runs fp W goal i S I (Linux.failAmong usual others : M α) v P E :=
  Runs.choose (c := .errno usual others) calm fun error allowed =>
    fails error (by simpa [KernelChoice.allows] using allowed)

theorem Slight.doubted (l : Linked B input v) (quiet : Quiet v.kernel B.thread) :
    Slight B input v (Agree.doubted v []) :=
  ⟨{ l with calm := ⟨rfl, l.calm.2⟩ }, { quiet with }, rfl, rfl⟩

/-- A refusal changes only the record of the allocator and what is known of splits. -/
theorem handOver_refused {p : PageRange} {t : Settlement} {x : MmState} (none : t.pages = none) :
    ∃ seam history, Runs.handOver (fun _ => wish cause p) mapNew t x =
      { x with stack.seam := seam, allocHistory := history } := by
  refine ⟨(splitStack (wish cause p).splits x).stack.seam, (wish cause p, .none) :: x.allocHistory, ?_⟩
  simp only [Runs.handOver, none, Option.map_none, Option.getD_none]
  rfl

theorem refused_errors {x : MmState} {free : Bool} {error : Option Errno} :
    (error.filter ((ENOMEM :: if free then x.mapErrors cause else mapDenied).contains)).getD ENOMEM ∈
      [EINVAL, EPERM, EACCES, ENOMEM, EAGAIN] := by
  cases h : error.filter ((ENOMEM :: if free then x.mapErrors cause else mapDenied).contains) with
  | none => simp
  | some e =>
    have ⟨_, known⟩ := Option.filter_eq_some_iff.1 h
    have known := List.contains_iff_mem.1 known
    simp only [MmState.mapErrors, mapDenied] at known
    show e ∈ _
    split at known
    · split at known <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at known ⊢ <;> grind
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at known ⊢
      grind

/-- `mmap` of zeros, from the choice of the place on. -/
theorem mapWithin_steps (l : Linked B input v) (quiet : Quiet v.kernel B.thread)
    (told : ∀ trace, goal.allowed trace) (off : r.filter (·.1 != (v.kernel.task i).tid) = []) :
    Yields fp W goal i S (Unlisted B input v (PageRange.of 0#64 size).count i)
      (mapWithin .any cause (some anywhere) (.of 0#64 size) 3#64 fun _ => ENOMEM) (doubted v r) := by
  have calm : Undisturbed v.kernel := ⟨l.calm.2.2.2, l.calm.2.2.1⟩
  refine Runs.allocate (calm : Undisturbed (doubted v r).kernel) l.private'.1 told
    fun choice s y settled e => ?_
  have refused (missed : s.pages = none) : Undisturbed y.kernel ∧
      Slight B input v { y with kernel := leaveList i y.kernel } := by
    have ⟨seam, history, same⟩ := handOver_refused (cause := cause) (p := .of 0#64 size)
      (x := (doubted v r).kernel.mm) missed
    subst e
    refine ⟨⟨l.calm.2.2.2, (congrArg (·.expectedFaults) same).trans l.calm.2.2.1⟩, ?_⟩
    show Slight B input v { v with kernel := leaveList i { v.kernel with mm := _ } }
    rw [same]
    refine ⟨{ l with calm := ⟨off, l.calm.2⟩ }, { quiet with }, rfl, rfl⟩
  have granted (q) (given : s.pages = some q) : Undisturbed y.kernel ∧
      Unlisted B input v (PageRange.of 0#64 size).count i q.address
        { y with kernel := onMm (setPageState q [.inTransition] .normal) y.kernel } := by
    have ⟨count, low, high, free⟩ := outcome_free (cause := cause) (p := .of 0#64 size) (q := q)
      (x := (doubted v r).kernel) (verdict := s.verdict) (by subst settled; exact given)
    have ⟨pages, locked, z, same, open_, got⟩ := furnished_eq (cause := cause) (p := .of 0#64 size)
      (x := (doubted v r).kernel.mm) given ⟨l.unlocked.1, l.unlocked.2.1⟩
    have faults := (congrArg (·.expectedFaults) same).trans l.calm.2.2.1
    subst e
    refine ⟨⟨l.calm.2.2.2, faults⟩, ⟨l.calm.2.2.2, faults⟩, .inr ⟨q, rfl, count, ?_⟩⟩
    show Placed B input v q { v with kernel := leaveList i { v.kernel with
      mm := setPageState q [.inTransition] .normal
        (Runs.handOver (fun _ => wish cause (.of 0#64 size)) mapNew s (doubted v r).kernel.mm) } }
    rw [same]
    have s := (Slight.doubted l quiet).link.placed (Slight.doubted l quiet).quiet low high free
      (z := z) open_ got
    show Placed B input v q { v with kernel := onMm (fun x => { Agree.furnished x pages
      (v.kernel.nextFrame + q.count) locked z with
      remapping := r.filter (·.1 != (v.kernel.task i).tid) }) v.kernel }
    rw [off]
    exact ⟨⟨s.link, s.quiet, rfl, Nat.le_refl _, s.pages⟩, low, high, free⟩
  refine ⟨?_, fun q pages => ?_, fun pages => ?_, fun error pages _ => ?_⟩
  · cases pages : s.pages with
    | none => exact (refused pages).1
    | some q => exact (granted q pages).1
  · exact Runs.modifyMm (granted q pages).2.1 (granted q pages).2
  · exact ⟨(refused pages).1, .inl ⟨errors_small refused_errors, (refused pages).2⟩⟩
  · refine ⟨(refused pages).1, .inl ⟨errors_small refused_errors, ?_⟩⟩
    have now := (refused pages).2
    refine ⟨now.link.noted rfl fun _ => rfl, now.quiet, now.pages, now.mem⟩

/-- The flags of Doppio's `mmap`: private, anonymous, not reserved. -/
abbrev plainZeros : U64 := 16418#64

theorem mapAnonymous_steps (l : Linked B input v) (quiet : Quiet v.kernel B.thread)
    (told : ∀ trace, goal.allowed trace) (off : r.filter (·.1 != (v.kernel.task i).tid) = []) :
    Yields fp W goal i S (Unlisted B input v (PageRange.of 0#64 size).count i)
      (mapAnonymous .any cause plainZeros 0#64 size 3#64) (doubted v r) := by
  have calm : Undisturbed (doubted v r).kernel := ⟨l.calm.2.2.2, l.calm.2.2.1⟩
  have still : Slight B input v { doubted v r with kernel := leaveList i (doubted v r).kernel } := by
    show Slight B input v (doubted v (r.filter (·.1 != (v.kernel.task i).tid)))
    rw [off]
    exact .doubted l quiet
  have fails {usual} {k : Unit → M U64}
      (small : ∀ e ∈ usual :: mapDenied, e ∈ [EINVAL, EPERM, EACCES, ENOMEM, EAGAIN]) :
      Yields fp W goal i S (Unlisted B input v (PageRange.of 0#64 size).count i)
        ((failAmong usual mapDenied : M Unit).bind k) (doubted v r) :=
    Runs.bind (Runs.failAmong calm fun e known => ⟨calm, .inl ⟨errors_small (small e known), still⟩⟩)
  have near : (doubted v r).kernel.isHigh (.of 0#64 size) = false := by
    refine Bool.and_eq_false_iff.2 (.inr (Bool.eq_false_iff.2 fun yes => ?_))
    exact absurd (leb_iff.1 yes) (show ¬ userPages ≤ 0 by decide)
  have room : (doubted v r).kernel.roomFor (.of 0#64 size) = anywhere := by
    rw [State.roomFor, near]; rfl
  refine Runs.get calm ?_
  refine Runs.when (fun _ => fails (by decide)) fun _ => ?_
  refine Runs.when (fun _ => fails (by decide)) fun _ => ?_
  refine Runs.when (fun yes => absurd yes (by decide)) fun _ => ?_
  show Yields fp W goal i S _ (mapWithin .any cause (some ((doubted v r).kernel.roomFor (.of 0#64 size)))
    (.of 0#64 size) 3#64 fun _ => ENOMEM) _
  rw [room]
  exact mapWithin_steps l quiet told off

theorem Mmapped.files {a : U64} (now : Mmapped B input v n a y) : y.kernel.files = [] := by
  rcases now with ⟨_, now⟩ | ⟨_, _, _, now⟩ <;> exact now.link.private'.1

/-- **The code of `mmap`** for zeros, from `Linked` to `Linked`. -/
theorem mmap_steps (l : Linked B input v) (quiet : Quiet v.kernel B.thread)
    (told : ∀ trace, goal.allowed trace) :
    Yields fp W goal i S (Mmapped B input v (PageRange.of 0#64 size).count)
      ((inDoubt i fun _ => nowhere).bind fun _ => ensuring
        (populating size (mmap .any cause 0#64 size 3#64 plainZeros fd 0#64))
        (modifyState (leaveList i))) v := by
  have calm : Undisturbed v.kernel := ⟨l.calm.2.2.2, l.calm.2.2.1⟩
  refine Runs.modifyState calm ⟨rfl, rfl, rfl⟩ ?_
  have inner : Yields fp W goal i S (Unlisted B input v (PageRange.of 0#64 size).count i)
      (populating size (mmap .any cause 0#64 size 3#64 plainZeros fd 0#64))
      (doubted v (((v.kernel.task i).tid, v.kernel.clip nowhere) :: v.kernel.remapping)) := by
    refine Runs.bind (Runs.mono (fun a y now => ?_) (fun _ _ now => now)
      (P := Unlisted B input v (PageRange.of 0#64 size).count i) ?_)
    · refine Runs.bind (Runs.getMm now.1 (Runs.getMm now.1 (Runs.demanded ?_ now)))
      rw [show y.kernel.mm.files = [] from now.2.files]
      rfl
    · refine Runs.failIf (fun yes => absurd yes (by decide)) fun _ => ?_
      refine Runs.demand (by decide) ?_
      show Yields fp W goal i S _ ((mapAnonymous .any cause plainZeros 0#64 size 3#64).bind pure) _
      refine Runs.bind (mapAnonymous_steps l quiet told ?_)
      simp [l.calm.1]
  refine Runs.attempt (Runs.mono (fun a y now => ?_) (fun e y now => ?_) inner)
  · exact Runs.modifyState now.1 ⟨rfl, rfl, rfl⟩ now.2
  · exact Runs.modifyState now.1 ⟨rfl, rfl, rfl⟩ now.2

end

/-! ## Doppio's `mmap` -/

theorem mmap_wp {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
    {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat} {S : Scope}
    {u : UserRegs} {v : View interface State} {Q : UserRegs → View interface State → Prop} {size : U64}
    (l : Linked B input v) (quiet : Quiet v.kernel B.thread) (told : ∀ trace, goal.allowed trace)
    (rdi : u.gpr.get .rdi = 0#64) (rsi : u.gpr.get .rsi = size) (rdx : u.gpr.get .rdx = 3#64)
    (r10 : u.gpr.get .r10 = plainZeros) (r9 : u.gpr.get .r9 = 0#64)
    (back : ∀ a y, Mmapped B input v (PageRange.of 0#64 size).count a y →
      Ready y.kernel i ∧ Resumed Q (returned u a) y) :
    KernelProgWp fp S.linux W goal i Q
      ((toWord (doSyscall .any S i u .mmap)).bind (syscallReturn i u)) [] v := by
  subst rsi
  refine Runs.wp (I := fun _ => True) (P := Mmapped B input v (PageRange.of 0#64 (u.gpr.get .rsi)).count)
    (fun a y now => finish_wp (back a y now).1 rfl (back a y now).2) ?_
  show Runs fp W goal i S _ (changingSpace ((inDoubt i fun _ =>
      if has (u.gpr.get .r10) MAP_FIXED then .of (u.gpr.get .rdi) (u.gpr.get .rsi) else nowhere).bind
    fun _ => ensuring (populating (u.gpr.get .rsi) (mmap .any ⟨.mmap, syscallArgs u⟩ (u.gpr.get .rdi)
      (u.gpr.get .rsi) (u.gpr.get .rdx) (u.gpr.get .r10) (u.gpr.get .r8) (u.gpr.get .r9)))
      (modifyState (leaveList i)))) _ _ _
  rw [rdi, rdx, r10, r9]
  exact Runs.changing (mmap_steps l quiet told)

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {args : List (List UInt8)}
  {waits : Prop} {code : List (Nat × List Byte)} {subset : InstrSet} {config : UserConfig}
  {scope : Scope} {W : World interface ω} {side : Side} {input : Option Input}
  {v y : View interface State} {q : PageRange}
universe w

/-- The address `la` is on a page that was mapped at the start, with or without rights: the
program's image, the stack, the vDSO and its data. -/
def AtStart (B : Base f p0) (la : Nat) : Prop := (B.pages.get (la / pageBytes)).isSome = true

/-- **The call `mmap`, with all that is known of the new pages.** `maps` may use that they were not
mapped at the start (`AtStart`), nor just before the call, not even without rights. -/
theorem Here.mmap {p : Proc} {u : UserRegs} {next : Int64} {mid : Proc → Prop}
    (here : Here ((surroundings.{w} B args waits code subset config scope W).setup f args p0 side) p u v)
    (number : p.m.data.regs.rax.toNat = sysNumber .mmap)
    (asked : p.m.data.regs.rdi.toBitVec = 0#64 ∧ p.m.data.regs.rdx.toBitVec = 3#64 ∧
      p.m.data.regs.r10.toBitVec = 16418#64 ∧ p.m.data.regs.r9.toBitVec = 0#64)
    (fails : ∀ res : BitVec 64, 2 ^ 64 - 4096 < res.toNat →
      Outcome p next mid res p.m.data.dmem p.input)
    (maps : ∀ a : BitVec 64, Fresh (AtStart B) p.m.data.dmem a (pageUp p.m.data.regs.rsi.toNat) →
      (∀ k < pageUp p.m.data.regs.rsi.toNat, v.kernel.pages.get ((a.toNat + k) / pageBytes) = none) →
      Outcome p next mid a (Mem.storeBytes p.m.data.dmem a
        (List.replicate (pageUp p.m.data.regs.rsi.toNat) 0)) p.input)
    {w : UserRegs} {rcx r11 : U64} (plain : Plain w)
    (entry : intRegs w = { ((intRegs u).set .rcx rcx).set .r11 r11 with rip := next.toBitVec }) :
    KernelProgWp (rights B.pages.space) scope.linux W (goal.{w} args waits) B.thread
      (fun w' v' => ∃ q, mid q ∧
        Here ((surroundings.{w} B args waits code subset config scope W).setup f args p0 side) q w' v')
      (syscall .any scope B.thread w) [] v := by
  have l : Linked B p.input v := here.link
  have quiet : Quiet v.kernel B.thread := here.quiet
  have ⟨rax, rdi, rsi, rdx, r10, r9⟩ := here.arguments entry
  refine call_wp (c := .mmap) nofun number rax l.passes ?_
  refine mmap_wp l quiet (fun _ => trivial) (rdi.trans asked.1) rsi (rdx.trans asked.2.1)
    (r10.trans asked.2.2.1) (r9.trans asked.2.2.2) ?_
  rintro a y (⟨small, s⟩ | ⟨q, rfl, count, s⟩)
  · exact ⟨s.link.ready s.quiet, here.same plain entry (fails a small) s.quiet s.pages s.mem s.link⟩
  have size : pageUp p.m.data.regs.rsi.toNat = q.count * 4096 := by rw [count]; rfl
  have top := s.high
  unfold PageRange.stop userPages at top
  have free (k) (small : k < q.count * 4096) :
      v.kernel.pages.get ((BitVec.toNat q.address + k) / pageBytes) = none :=
    s.free _ (s.address ▸ (s.byte small).2)
  have ⟨e, space, footprint, rel⟩ := here.memory
  refine ⟨s.link.ready s.quiet, here.back plain entry (maps q.address ⟨?_, ?_, ?_, ?_⟩ ?_) s.quiet
    (s.apart l here.apart) (fun e' space' footprint' => ?_) (fun _ _ => s.mem ▸ rfl) s.link⟩
  · rw [s.address]
    omega
  · rw [s.address, size]
    omega
  · intro k small there
    rw [size] at small
    have ⟨_, a, found⟩ := here.held there
    have ⟨m, mapped, _⟩ := held_of found
    rw [(s.byte small).1, s.free _ (s.byte small).2] at mapped
    exact absurd mapped nofun
  · intro k small there
    rw [size] at small
    simp [AtStart, (l.outside (free k small)).1] at there
  · exact fun k small => free k (size ▸ small)
  · rw [size]
    exact s.memory l rel space footprint space' footprint' fun x _ => s.zeros _ x

/-- **Rattle's Linux answers `mmap` as Doppio's contract admits.** -/
theorem answers_mmap :
    Answers (surroundings.{w} B args waits code subset config scope W) f args p0 side .mmap := by
  intro p u v next mid _ number _ _ ⟨rdi, rdx, r10, r9, fails, maps⟩ here w rcx r11 plain entry
  refine here.mmap number ⟨rdi, rdx, r10, r9⟩ fails (fun a ⟨start, low, new, out⟩ _ =>
    maps a ⟨start, low, new, fun k small there => out k small ?_⟩) plain entry
  have ⟨a, found⟩ := Option.isSome_iff_exists.1 (B.image _ there).2
  have ⟨m, mapped, _⟩ := mapping_of found
  obtain ⟨m, held, rfl⟩ := Option.map_eq_some_iff.1 mapped
  exact Option.isSome_iff_exists.2 ⟨m, held⟩
end

end Agree
