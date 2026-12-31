module

public import Agree.Process.Frames
public import Agree.Process.Space

/-!
# What new pages do

When Rattle's kernel grants an `mmap` of zeros, the pages were not mapped before (`outcome_free`), and each has a
frame that was not in use. This file says what the grant does to the kernel's pages (`furnished_eq`), and that it is a
case of `Refilled` (`Placed`, `Linked.placed`). `Agree/Process/Mmap.lean` follows the code of the call.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel pageUp Fresh)

/-! ## New pages -/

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
          some ⟨x.nextFrame + (i - q.first), true, true, false, .normal⟩ else x.pages.get i := by
  have lift : liftStack (wish cause p).removed.contains (mapNew q x) = mapNew q x := by
    refine ite_eq_left (Bool.or_eq_true_iff.2 (.inl ?_))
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
    cases inside : q.contains i with
    | false => rfl
    | true =>
      rw [← Nat.add_sub_assoc (contains_iff.1 inside).1]
      rfl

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
    (y : View interface State) : Prop extends Refilled B input v q v.kernel.nextFrame y where
  low : 0 < q.first
  high : q.stop < userPages
  /-- They were not mapped at all, not even without rights. -/
  free : ∀ i, q.contains i = true → v.kernel.pages.get i = none

/-- **The invariant again.** -/
theorem Linked.placed (l : Linked B input v) (quiet : Quiet v.kernel B.thread)
    (low : 0 < q.first) (high : q.stop < userPages)
    (free : ∀ i, q.contains i = true → v.kernel.pages.get i = none)
    {pages : PageMap} {locked : X86.Table Nat Bool} {z : MmState}
    (unlocked : ∀ i, locked.get i = false)
    (got : ∀ i, pages.get i = if q.contains i then
      some ⟨v.kernel.nextFrame + (i - q.first), true, true, false, .normal⟩
      else v.kernel.pages.get i) :
    Placed B input v q { v with kernel := onMm (fun x =>
      furnished x pages (v.kernel.nextFrame + q.count) locked z) v.kernel } := by
  refine ⟨l.refilled quiet (Nat.le_refl _) (Nat.le_refl _) (fun i inside => ?_) unlocked got,
    low, high, free⟩
  have := contains_iff.1 inside
  unfold PageRange.stop at high
  exact ⟨(l.outside (free i inside)).1, by omega, by omega⟩

theorem Placed.address (s : Placed B input v q y) : BitVec.toNat q.address = q.first * 4096 := by
  have := s.high
  unfold PageRange.stop userPages at this
  show (BitVec.ofNat 64 (q.first * 4096)).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

/-- **Zeros in the new pages**, in Doppio's memory. -/
theorem Placed.zeros (s : Placed B input v q y) (d : DataMem) (x : BitVec 64) :
    (Mem.storeBytes d q.address (List.replicate (q.count * 4096) 0))[x]? =
      if q.contains (x.toNat / pageBytes) then some 0 else d[x]? := by
  refine zeros_written s.address (.inr ?_) d x
  have := s.high
  rw [s.address]
  unfold PageRange.stop userPages at this
  omega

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

end

end Agree
