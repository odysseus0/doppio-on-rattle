module

public import Agree.ProcessMadvise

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

/-! ## New pages -/

/-- `x` with other pages, more frames in use and other locks, and with the notes of `y` about rights,
totals and mappings. -/
def furnished (x : MmState) (pages : PageMap) (next : Nat) (locked : X86.Table Nat Bool) (y : MmState) :
    MmState :=
  { x with
    pages := pages, nextFrame := next, locked := locked, forkAdvice := y.forkAdvice
    rightsExact := y.rightsExact, mapped := y.mapped, resident := y.resident
    runEnds := y.runEnds, allocHistory := y.allocHistory, stack.seam := y.stack.seam }

/-- The request that `mmap` makes for `count` pages at any place. -/
abbrev wish (cause : SyscallArgs) (p : PageRange) : AllocRequest :=
  .map cause nowhere nowhere p (some anywhere)

/-- What a grant does: the pages of `q` are mapped, and in doubt until the next step promises them. -/
abbrev mapNew (q : PageRange) (x : MmState) : MmState :=
  setPageState q [.normal] .inTransition (mapFresh q 3#64 x)

theorem locks_none {locked : X86.Table Nat Bool} (none : ∀ i, locked.get i = false) :
    ∀ {l : List Nat} {i}, (l.foldl (fun t page => t.set page false) locked).get i = false := by
  intro l
  induction l generalizing locked with
  | nil => exact none _
  | cons k l ih =>
    refine ih fun i => ?_
    rw [Table.get_set']
    split
    · rfl
    · exact none i

/-- **What `mmap` does to the space** when the place `q` is granted. -/
theorem furnished_eq {x : MmState} {cause : SyscallArgs} {p q : PageRange} {t : Settlement}
    (pages : t.pages = some q) (unlocked : x.locksNew = false ∧ ∀ i, x.locked.get i = false) :
    ∃ pages locked y, setPageState q [.inTransition] .normal
        (Runs.handOver (fun _ => wish cause p) mapNew t x) =
          furnished x pages (x.nextFrame + q.count) locked y ∧
      (∀ i, locked.get i = false) ∧
      ∀ i, pages.get i = if q.contains i then
          some ⟨x.nextFrame + i - q.first, true, true, false, .normal⟩ else x.pages.get i := by
  have lift : liftStack (wish cause p).removed.contains (mapNew q x) = mapNew q x := by
    refine if_pos (Bool.or_eq_true_iff.2 (.inl ?_))
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.2 fun yes => Nat.not_lt_zero _ (contains_iff.1 yes).2
  let y := setPageState q [.inTransition] .normal
    (Runs.handOver (fun _ => wish cause p) mapNew t x)
  have e : y = furnished x y.pages (x.nextFrame + q.count) (x.locksWith q fun _ => x.locksNew) y := by
    simp only [y, Runs.handOver, pages, Option.map_some, Option.getD_some, lift]
    rfl
  refine ⟨_, _, _, e, fun i => ?_, fun i => ?_⟩
  · unfold MmState.locksWith
    simp only [unlocked.1]
    exact locks_none unlocked.2
  · simp only [y, Runs.handOver, pages, Option.map_some, Option.getD_some, lift]
    refine (get_steps (f := fun _ => Option.map fun m : UserPage =>
      { m with state := if [PageState.inTransition].contains m.state then .normal else m.state })).trans ?_
    have second := get_steps (p := q) (i := i) (t := (mapFresh q 3#64 x).pages)
      (f := fun _ => Option.map fun m : UserPage =>
        { m with state := if [PageState.normal].contains m.state then .inTransition else m.state })
    have first := get_steps (p := q) (i := i) (t := x.pages)
      (f := fun page _ => some (mappingOf 3#64 (x.nextFrame + page - q.first) .normal))
    show (if _ then ((mapNew q x).pages.get i).map _ else (mapNew q x).pages.get i) = _
    rw [show (mapNew q x).pages.get i = _ from second, show (mapFresh q 3#64 x).pages.get i = _ from first]
    cases q.contains i <;> rfl

/-- **A place that is granted** was free, and is in user memory. -/
theorem outcome_free {x : State} {cause : SyscallArgs} {p q : PageRange} {verdict : AllocVerdict}
    (granted : (wish cause p).outcome x verdict = some q) :
    q.count = p.count ∧ 0 < q.first ∧ q.stop < userPages ∧
      ∀ i, q.contains i = true → x.pages.get i = none := by
  cases verdict with
  | refuse error => exact absurd granted nofun
  | allow first =>
    unfold AllocRequest.outcome at granted
    have ⟨e, fine⟩ := Option.filter_eq_some_iff.1 granted
    cases Option.some.inj e
    simp only [Bool.and_eq_true] at fine
    obtain ⟨⟨⟨room, fits⟩, -⟩, -⟩ := fine
    have room := Bool.and_eq_true_iff.1 room
    have low : 1 ≤ first := leb_iff.1 room.1
    have high : first + p.count ≤ 1 + (userPages - 2) := leb_iff.1 room.2
    refine ⟨rfl, low, ?_, fun i inside => ?_⟩
    · show first + p.count < 2 ^ 35
      have : 1 + (userPages - 2) = 2 ^ 35 - 1 := rfl
      omega
    · have fits := List.all_eq_true.1 (Bool.and_eq_true_iff.1 fits).2 i (mem_toList.2 inside)
      rcases Bool.or_eq_true_iff.1 fits with old | free
      · obtain ⟨r, member, inside⟩ := List.any_eq_true.1 old
        have : r = nowhere := by
          split at member <;> simp at member
          exact member
        subst this
        exact absurd (contains_iff.1 inside).2 (Nat.not_lt_zero _)
      · exact Option.isNone_iff_eq_none.1 free

section
variable {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {v y : View interface State} {q : PageRange}

/-- **A page that is not mapped was not mapped at the start.** So it is outside the stack and the vDSO,
with the data pages of the vDSO, which have no rights. -/
theorem Linked.outside (l : Linked B input v) {i : Nat} (free : v.kernel.pages.get i = none) :
    B.pages.get i = none ∧ B.vdso.contains i = false ∧ B.stack.contains i = false := by
  have none_ : B.pages.get i = none := by
    cases h : B.pages.get i with
    | none => rfl
    | some m => exact absurd ((l.kept i m h).symm.trans free) nofun
  refine ⟨none_, Bool.eq_false_iff.2 fun yes => ?_, Bool.eq_false_iff.2 fun yes => ?_⟩
  · simpa [none_] using B.vdsoMapped i yes
  · simpa [none_] using B.stackMapped i yes

/-- **What `mmap` leaves**: the pages of `q` are new, and the rest of the space is as it was. -/
structure Placed (B : Base f p0) (input : Option Input) (v : View interface State) (q : PageRange)
    (y : View interface State) : Prop where
  link : Linked B input y
  quiet : Quiet y.kernel B.thread
  mem : y.mem = v.mem
  low : 0 < q.first
  high : q.stop < userPages
  /-- They were not mapped at all, not even without rights. -/
  free : ∀ i, q.contains i = true → v.kernel.pages.get i = none
  pages : ∀ i, y.kernel.pages.get i = if q.contains i then
    some ⟨v.kernel.nextFrame + i - q.first, true, true, false, .normal⟩ else v.kernel.pages.get i

/-- **The invariant again.** -/
theorem Linked.furnished (l : Linked B input v) (quiet : Quiet v.kernel B.thread)
    (low : 0 < q.first) (high : q.stop < userPages)
    (free : ∀ i, q.contains i = true → v.kernel.pages.get i = none)
    {pages : PageMap} {locked : X86.Table Nat Bool} {z : MmState}
    (unlocked : ∀ i, locked.get i = false)
    (got : ∀ i, pages.get i = if q.contains i then
      some ⟨v.kernel.nextFrame + i - q.first, true, true, false, .normal⟩ else v.kernel.pages.get i) :
    Placed B input v q { v with kernel := onMm (fun x =>
      Agree.furnished x pages (v.kernel.nextFrame + q.count) locked z) v.kernel } := by
  have cases_ (i m) (mapped : pages.get i = some m) : (q.contains i = true ∧
      m = ⟨v.kernel.nextFrame + i - q.first, true, true, false, .normal⟩) ∨
      (q.contains i = false ∧ v.kernel.pages.get i = some m) := by
    rw [got] at mapped
    cases inside : q.contains i with
    | true => exact .inl ⟨rfl, (Option.some.inj (by simpa [inside] using mapped)).symm⟩
    | false => exact .inr ⟨rfl, by simpa [inside] using mapped⟩
  refine ⟨{ l with
    unlocked := ⟨l.unlocked.1, unlocked, l.unlocked.2.2⟩
    used := ?_, kept := ?_, new := ?_, grown := ?_, zeros := ?_ },
    { quiet with }, rfl, low, high, free, got⟩
  · intro i m mapped
    show 0 < i ∧ i + 1 < userPages ∧ m.frame < v.kernel.nextFrame + q.count
    rcases cases_ i m mapped with ⟨inside, rfl⟩ | ⟨_, mapped⟩
    · have := contains_iff.1 inside
      unfold PageRange.stop at high
      refine ⟨by omega, by omega, ?_⟩
      show v.kernel.nextFrame + i - q.first < _
      omega
    · have := l.used i m mapped
      omega
  · intro i m mapped
    refine (got i).trans ?_
    rw [if_neg fun inside => absurd ((free i inside).symm.trans (l.kept i m mapped)) nofun]
    exact l.kept i m mapped
  · intro i m mapped old
    rcases cases_ i m mapped with ⟨inside, rfl⟩ | ⟨_, mapped⟩
    · refine ⟨rfl, ?_⟩
      have := l.grown
      have := contains_iff.1 inside
      show B.frames ≤ v.kernel.nextFrame + i - q.first
      omega
    · exact l.new i m mapped old
  · have := l.grown
    show B.frames ≤ v.kernel.nextFrame + q.count
    omega
  · intro a above
    refine l.zeros a (Nat.le_trans (Nat.mul_le_mul_right _ ?_) above)
    show v.kernel.nextFrame ≤ v.kernel.nextFrame + q.count
    omega

/-! ## What the program sees -/

/-- Where an address now leads: in the new pages to a new frame, and elsewhere where it did. -/
theorem Placed.lookup (s : Placed B input v q y) {kind : AccessKind} {la a : Nat}
    (found : y.kernel.space.lookup kind la = some a) :
    (q.contains (la / pageBytes) = true ∧
        a = (v.kernel.nextFrame + la / pageBytes - q.first) * pageBytes + la % pageBytes) ∨
      (q.contains (la / pageBytes) = false ∧ v.kernel.space.lookup kind la = some a) := by
  have ⟨m, mapped, allowed, at_⟩ := held_of found
  have mapped := (s.pages _).symm.trans mapped
  cases inside : q.contains (la / pageBytes) with
  | true =>
    rw [if_pos inside] at mapped
    cases mapped
    exact .inl ⟨rfl, at_.symm⟩
  | false =>
    rw [if_neg (by simp [inside])] at mapped
    exact .inr ⟨rfl, at_ ▸ lookup_held mapped allowed⟩

theorem Placed.lookup_out (s : Placed B input v q y) {kind : AccessKind} {la a : Nat}
    (out : q.contains (la / pageBytes) = false) (found : v.kernel.space.lookup kind la = some a) :
    y.kernel.space.lookup kind la = some a := by
  have ⟨m, mapped, allowed, at_⟩ := held_of found
  rw [← at_]
  exact lookup_held ((s.pages _).trans (by rw [if_neg (by simp [out])]; exact mapped)) allowed

theorem Placed.lookup_in (s : Placed B input v q y) {kind : AccessKind} {la : Nat}
    (inside : q.contains (la / pageBytes) = true) (data : kind = .read ∨ kind = .write) :
    y.kernel.space.lookup kind la =
      some ((v.kernel.nextFrame + la / pageBytes - q.first) * pageBytes + la % pageBytes) := by
  have mapped := (s.pages _).trans (if_pos inside)
  have allowed : (UserPage.mk (v.kernel.nextFrame + la / pageBytes - q.first) true true
      false .normal).promised.allows kind = true := by rcases data with rfl | rfl <;> rfl
  have found := lookup_held mapped allowed
  exact found

theorem Placed.apart (s : Placed B input v q y) (l : Linked B input v)
    (apart : v.kernel.space.Apart) : y.kernel.space.Apart := by
  intro kind kind' la la' a found found'
  rcases s.lookup found with ⟨inside, e⟩ | ⟨out, found⟩ <;>
    rcases s.lookup found' with ⟨inside', e'⟩ | ⟨out', found'⟩
  · have := contains_iff.1 inside
    have := contains_iff.1 inside'
    unfold pageBytes at *
    omega
  · have := (l.reach found').1
    have := contains_iff.1 inside
    unfold pageBytes at *
    omega
  · have := (l.reach found).1
    have := contains_iff.1 inside'
    unfold pageBytes at *
    omega
  · exact apart _ _ _ _ _ found found'

theorem Placed.address (s : Placed B input v q y) : BitVec.toNat q.address = q.first * 4096 := by
  have := s.high
  unfold PageRange.stop userPages at this
  show (BitVec.ofNat 64 (q.first * 4096)).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

/-- The bytes of the new pages. -/
theorem Placed.range (s : Placed B input v q y) (x : BitVec 64) :
    q.contains (x.toNat / pageBytes) = true ↔ (x - q.address).toNat < q.count * 4096 := by
  have := x.isLt
  have := s.high
  have := s.address
  unfold PageRange.stop userPages at *
  rw [contains_iff, BitVec.toNat_sub, s.address]
  unfold pageBytes
  omega

/-- **The memory again**: zeros in the new pages, and the rest is as it was. -/
theorem Placed.memory (s : Placed B input v q y) (l : Linked B input v) {W : BitVec 64 → Prop}
    {d : DataMem} {e e' : WpEnv} (old : MemRel e W d v.mem) (space : e.space = v.kernel.space)
    (rights_ : e.footprint = rights B.pages.space) (space' : e'.space = y.kernel.space)
    (rights' : e'.footprint = rights B.pages.space) :
    MemRel e' W (Mem.storeBytes d q.address (List.replicate (q.count * 4096) 0)) y.mem := by
  have top := s.high
  unfold PageRange.stop userPages at top
  have length : (List.replicate (q.count * 4096) (0 : UInt8)).length = q.count * 4096 :=
    List.length_replicate
  have fits : (List.replicate (q.count * 4096) (0 : UInt8)).length ≤ 2 ^ 64 := by omega
  have outside (x : BitVec 64) (h : q.contains (x.toNat / pageBytes) = false) :
      (Mem.storeBytes d q.address (List.replicate (q.count * 4096) 0))[x]? = d[x]? :=
    ConLecheX86.Start.getElem?_storeBytes_out fits
      (length.symm ▸ fun yes => by simp [(s.range x).2 yes] at h)
  have inside_ (x : BitVec 64) (h : q.contains (x.toNat / pageBytes) = true) :
      (Mem.storeBytes d q.address (List.replicate (q.count * 4096) 0))[x]? = some 0 := by
    have e : q.address + BitVec.ofNat 64 (x - q.address).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have got := ConLecheX86.Start.getElem?_storeBytes_in (m := d) (a := q.address) fits
      (i := (x - q.address).toNat) (length.symm ▸ (s.range x).1 h)
    rw [e] at got
    exact got.trans (congrArg _ (List.getElem_replicate _))
  have was (x : BitVec 64) (h : q.contains (x.toNat / pageBytes) = false)
      (there : x ∈ Mem.storeBytes d q.address (List.replicate (q.count * 4096) 0)) : x ∈ d := by
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at there ⊢
    rwa [outside x h] at there
  refine ⟨fun x there => ?_, fun x b held => ?_, fun x there allowed => ?_⟩ <;>
    cases inside : q.contains (x.toNat / pageBytes) with
    | true => ?_
    | false => ?_
  · have := (contains_iff.1 inside).2
    unfold pageBytes at this
    omega
  · exact old.low x (was x inside there)
  · rw [space', rights']
    refine ⟨_, s.lookup_in inside (.inl rfl), trivial, ?_⟩
    cases (inside_ x inside).symm.trans held
    rw [s.mem]
    refine l.zeros _ ?_
    have := (contains_iff.1 inside).1
    unfold pageBytes at *
    omega
  · rw [space', rights']
    have ⟨a, found, _, value⟩ := old.read x b (outside x inside ▸ held)
    exact ⟨a, s.lookup_out inside (space ▸ found), trivial, s.mem ▸ value⟩
  · rw [space', rights']
    refine ⟨_, s.lookup_in inside (.inl rfl), s.lookup_in inside (.inr rfl), B.writable ?_⟩
    have := l.grown
    have := (contains_iff.1 inside).1
    unfold pageBytes at *
    omega
  · rw [space', rights']
    have ⟨a, found, found', writable⟩ := old.write x (was x inside there) allowed
    exact ⟨a, s.lookup_out inside (space ▸ found), s.lookup_out inside (space ▸ found'),
      rights_ ▸ writable⟩
end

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
    have s := (Slight.doubted l quiet).link.furnished (Slight.doubted l quiet).quiet low high free
      (z := z) open_ got
    show Placed B input v q { v with kernel := onMm (fun x => { Agree.furnished x pages
      (v.kernel.nextFrame + q.count) locked z with
      remapping := r.filter (·.1 != (v.kernel.task i).tid) }) v.kernel }
    rw [off]
    exact ⟨s.link, s.quiet, rfl, low, high, free, s.pages⟩
  refine ⟨?_, fun q pages => ?_, fun pages => ?_, fun error pages _ => ?_⟩
  · cases pages : s.pages with
    | none => exact (refused pages).1
    | some q => exact (granted q pages).1
  · exact Runs.modifyMm (granted q pages).2.1 (granted q pages).2
  · exact ⟨(refused pages).1, .inl ⟨errors_small refused_errors, (refused pages).2⟩⟩
  · refine ⟨(refused pages).1, .inl ⟨errors_small refused_errors, ?_⟩⟩
    have now := (refused pages).2
    refine ⟨now.link.noted (input' := input) ?_, now.quiet, now.pages, now.mem⟩
    cases input <;> rfl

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

theorem Placed.byte (s : Placed B input v q y) {k : Nat} (small : k < q.count * 4096) :
    BitVec.toNat (q.address + BitVec.ofNat 64 k) = q.first * 4096 + k ∧
      q.contains ((q.first * 4096 + k) / pageBytes) = true := by
  have := s.high
  unfold PageRange.stop userPages at this
  refine ⟨?_, contains_iff.2 ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, s.address]
    omega
  · unfold pageBytes
    omega

/-- The address `la` is on a page that was mapped at the start, with or without rights: the
program's image, the stack, the vDSO and its data. -/
def AtStart (B : Base f p0) (la : Nat) : Prop := (B.pages.get (la / pageBytes)).isSome = true

/-- So new pages, as `Here.mmap` has them, are outside the vDSO and the stack. -/
theorem Fresh.outside {d : DataMem} {a : BitVec 64} {n k : Nat} (new : Fresh (AtStart B) d a n)
    (small : k < n) : B.vdso.contains ((a.toNat + k) / pageBytes) = false ∧
      B.stack.contains ((a.toNat + k) / pageBytes) = false :=
  ⟨Bool.eq_false_iff.2 fun yes => new.2.2.2 k small (B.vdsoMapped _ yes),
    Bool.eq_false_iff.2 fun yes => new.2.2.2 k small (B.stackMapped _ yes)⟩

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
  have rax : w.gpr.get .rax = p.m.data.regs.rax.toBitVec := here.reg entry .rax
  have rdi : w.gpr.get .rdi = p.m.data.regs.rdi.toBitVec := here.reg entry .rdi
  have rsi : w.gpr.get .rsi = p.m.data.regs.rsi.toBitVec := here.reg entry .rsi
  have rdx : w.gpr.get .rdx = p.m.data.regs.rdx.toBitVec := here.reg entry .rdx
  have r10 : w.gpr.get .r10 = p.m.data.regs.r10.toBitVec := here.reg entry .r10
  have r9 : w.gpr.get .r9 = p.m.data.regs.r9.toBitVec := here.reg entry .r9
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
    exact s.memory l rel space footprint space' footprint'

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
