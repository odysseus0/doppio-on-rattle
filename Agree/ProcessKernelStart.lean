-- The lemmas under "From Rattle's proof of its demo" are Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import Agree.ProcessKernel

/-!
# The invariant holds at the start

`linked_start` shows that a process that Rattle's `Loaded` describes satisfies `Linked`. So the
invariant is not empty. The registers, the memory relation and `Entry` are in
`ProcessEntry.lean`.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux
open ConLecheX86.Start (Proc)

variable {x : ProcessImage} {boot : Boot} {file : File} {launch : Launch}

/-! ## From Rattle's proof of its demo -/

theorem space_apart {s : UserMachine interface State} (w : WellFormed s)
    (alone : s.kernel.shared = .const false) : s.kernel.space.Apart := by
  intro kind kind' la la' a found found'
  have ⟨y, held, _, e⟩ := held_of found
  have ⟨y', held', _, e'⟩ := held_of found'
  unfold pageBytes at *
  have page := (w.privateApart 0 0 _ _ y y' held held' (by omega)).resolve_right
    (by simp [alone])
  omega

theorem live_given {n : Nat} : ∀ {l : List Nat}, (l.foldr (fun n t => t.set n FdState.live)
    (Table.const .free)).get n = .live ↔ n ∈ l
  | [] => by simp
  | m :: l => by
    have := live_given (n := n) (l := l)
    simp only [List.foldr_cons, Table.get_set', List.mem_cons]
    split <;> simp_all

/-! ## The invariant -/

theorem stack_mapped (l : x.Valid boot file launch) {p : Nat}
    (inside : (PageRange.span x.stackLow (pagesFor x.stackTop)).contains p) :
    (x.pages.get p).isSome := by
  have ⟨low, high⟩ := Bool.and_eq_true_iff.1 inside
  replace low : x.stackLow ≤ p := (leb_iff ..).1 low
  replace high : p < x.stackLow + (pagesFor x.stackTop - x.stackLow) := ltb_iff.1 high
  have size := l.stackSize.1
  unfold pagesFor pageBytes at *
  have ⟨_, mapped⟩ := l.stack (p * 4096) (by unfold pageBytes; omega) (by omega)
  rw [show p * 4096 / pageBytes = p from Nat.mul_div_cancel p (by decide)] at mapped
  rw [mapped]
  rfl

theorem vdso_mapped (l : x.Valid boot file launch) {p : Nat} (inside : x.vdso.contains p) :
    (x.pages.get p).isSome := by
  have here := l.vdso
  have ⟨low, high⟩ := Bool.and_eq_true_iff.1 inside
  replace low := (leb_iff ..).1 low
  replace high := ltb_iff.1 high
  cases e : boot.vdsoFile with
  | none =>
    rw [e] at here
    rw [here.2.1] at high
    exact absurd high (Nat.not_lt_zero _)
  | some v =>
    rw [e] at here
    obtain ⟨page, at_⟩ := here
    by_cases h : p < page
    · have ⟨_, mapped⟩ := at_.data p low h
      rw [mapped]
      rfl
    · have stop := at_.pages.2
      have ⟨⟨_, mapped⟩, _⟩ := at_.image ((p - page) * 4096)
        (by unfold pagesFor pageBytes at *; omega)
      rw [show (page * pageBytes + (p - page) * 4096) / pageBytes = p by
        unfold pageBytes; omega] at mapped
      rw [mapped]
      rfl

theorem no_handlers (k : Signo) : (x.state boot launch).disposition k ≠ .handle := by
  have actions : (x.state boot launch).actions = launch.actions := rfl
  simp only [State.disposition, actions, Launch.actions, Table.get_ofFn]
  cases sigismember _ k <;> repeat' split
  all_goals simp_all

/-- What the loader fixes. `whole` and `image` relate it to the start state of Doppio's model. -/
def baseOf {f : Doppio.File} {p0 : Proc} (l : x.Valid boot file launch)
    (well : WellFormed (x.machine boot launch))
    (whole : ∀ (la : BitVec 64), (x.pages.space.lookup .read la.toNat).isSome → la ∈ p0.m.data.dmem)
    (image : ∀ la, f.image la → la < 2 ^ 47 ∧ (x.pages.space.lookup .read la).isSome)
    (output : 1 ∈ launch.descriptors ∧ 2 ∈ launch.descriptors) : Base f p0 where
  thread := 0
  pages := x.pages
  frames := x.frames + x.stackLow
  stack := .span x.stackLow (pagesFor x.stackTop)
  vdso := x.vdso
  descriptors := launch.descriptors
  below p m mapped := Nat.lt_of_lt_of_le (l.unused.1 p m mapped) (Nat.le_add_right ..)
  apart := space_apart well rfl
  whole := whole
  image := image
  stackMapped _ := stack_mapped l
  vdsoMapped _ := vdso_mapped l
  output := output

/-- **The invariant holds of the process that `execve` leaves.** The launch must have descriptors 1
and 2 open and a filter that lets the six calls pass, and must not ask for the optional promises
about descriptors and users, which say nothing if they are off. -/
theorem linked_start {f : Doppio.File} {p0 : Proc} (l : x.Valid boot file launch)
    (well : WellFormed (x.machine boot launch)) (whole) (image) (output)
    (passes : ∀ c ∈ doppioCalls, launch.seccomp.Passes c)
    (loose : launch.lowestFds = false ∧ launch.fdLimit = none ∧ launch.keepsIds = false) :
    Linked (baseOf (f := f) (p0 := p0) l well whole image output) none
      ⟨x.state boot launch, x.contents, []⟩ where
  passes := passes
  noHandlers := no_handlers
  unwoken := rfl
  loose := ⟨loose.1, congrArg (Option.map _) loose.2.1, loose.2.2⟩
  table := ⟨_, rfl, ⟨rfl, rfl⟩, fun _ n live => live_given.1 live, fun n which => by
    refine ⟨live_given.2 ?_, rfl, rfl⟩
    rcases which with rfl | rfl
    · exact output.1
    · exact output.2, nofun⟩
  calm := ⟨rfl, rfl, rfl, rfl⟩
  private' := ⟨rfl, fun _ => rfl⟩
  unlocked := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  used p m mapped := by
    have ⟨valid, below⟩ := well.pages 0 p m mapped
    exact ⟨ltb_iff.1 (Bool.and_eq_true_iff.1 valid).1, l.low p (Option.isSome_of_eq_some mapped), below⟩
  kept _ _ := id
  new p m mapped absent := absurd (absent.symm.trans mapped) nofun
  grown := Nat.le_refl _
  loaded := by
    refine ⟨fun r member => ?_, ?_, fun r member => ?_⟩
    · rcases List.mem_cons.1 member with rfl | member
      · exact Nat.le_refl _
      · cases List.mem_singleton.1 member
        show 0 + x.frames ≤ x.frames + x.stackLow
        omega
    · show 0 + x.frames ≤ x.frames + x.stackLow
      omega
    · cases List.mem_singleton.1 member
      exact Nat.le_refl _
  places := ⟨rfl, rfl⟩
  zeros a high := (well.zeros a high).1
  record := rfl

end Agree
