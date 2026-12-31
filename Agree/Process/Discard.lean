module

public import Agree.Process.Frames

/-!
# What giving pages back does

`madvise` with advice 4 (`MADV_DONTNEED`) gives pages back: each gets a new frame, which holds zeros. This file says
what that does to the kernel's pages (`discard_eq`), that it is a case of `Refilled` (`Linked.discarded`), and what
Doppio's memory holds afterwards (`changed_memory`). The pages must be ones that `mmap` gave (`Given`).
`Agree/Process/Madvise.lean` follows the code of the call.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel pageUp ChangedIn Mapped)

/-! ## Giving pages back -/

/-- No file is mapped or shared, and the frames of the loader and the stack are below `b`. -/
structure Bounded (b : Nat) (x : MmState) : Prop where
  files : x.files = []
  shared : ∀ a, x.shared.get a = false
  immovable : ∀ r ∈ x.immovable, r.stop ≤ b
  initial : x.initialFrames.stop ≤ b
  stack : ∀ r ∈ x.stack.frames, r.stop ≤ b

theorem Bounded.anonymous {b : Nat} {x : MmState} (l : Bounded b x) {p : Nat} {m : UserPage}
    (mapped : x.pages.get p = some m) (high : b ≤ m.frame) :
    x.anonymousAt p = true ∧ x.isStack p = false ∧ x.asLoaded p = false := by
  have out : ∀ r : FrameRange, r.stop ≤ b → r.contains m.frame = false := by
    intro r top
    refine Bool.eq_false_iff.2 fun yes => ?_
    have := ltb_iff.1 (Bool.and_eq_true_iff.1 yes).2
    omega
  have fixed : x.isImmovable m.frame = false := by
    refine Bool.or_eq_false_iff.2 ⟨l.shared _, List.any_eq_false.2 fun r member => ?_⟩
    simp [out r (l.immovable r member)]
  have first := out _ l.initial
  have gained : x.loadedOrGained m.frame = false := by
    refine List.any_eq_false.2 fun r member => ?_
    rcases List.mem_cons.1 member with rfl | member
    · simp [first]
    · simp [out r (l.stack r member)]
  simp [MmState.anonymousAt, MmState.isStack, MmState.asLoaded, mapped, fixed, first, gained]

/-- The state after `x` with other pages, more frames in use, and other totals. -/
def renewed (x : MmState) (pages : PageMap) (next : Nat) (ends : List Nat) (resident : Nat) :
    MmState :=
  { x with pages := pages, nextFrame := next, runEnds := ends, resident := resident }

theorem Bounded.renewed {b : Nat} {x : MmState} (l : Bounded b x) (pages : PageMap) (next : Nat)
    (ends : List Nat) (resident : Nat) : Bounded b (renewed x pages next ends resident) :=
  ⟨l.files, l.shared, l.immovable, l.initial, l.stack⟩

/-- Each page of `p` is mapped, to a frame from `b` up. -/
def Above (b : Nat) (x : MmState) (p : PageRange) : Prop :=
  ∀ i, p.contains i = true → ∃ m, x.pages.get i = some m ∧ b ≤ m.frame

theorem zeroPages_eq {b : Nat} {x : MmState} (l : Bounded b x) {p : PageRange} (more : p.count ≠ 0)
    (above : Above b x p) : ∃ pages ends resident,
      zeroPages p x = renewed x pages (x.nextFrame + p.count) ends resident ∧
      ∀ i, pages.get i = if p.contains i then
        (x.pages.get i).map fun m => { m with frame := x.nextFrame + i - p.first }
        else x.pages.get i := by
  have first : p.contains p.first = true := contains_iff.2 (by omega)
  have stack : x.stackOrFree p = false := by
    refine List.all_eq_false.2 ⟨p.first, mem_toList.2 first, ?_⟩
    have ⟨m, mapped, high⟩ := above _ first
    simp [(l.anonymous mapped high).2.1, MmState.surelyFree, MmState.surelyUnmapped, mapped]
  have sealed : ((List.range p.count).filter fun k =>
      ((x.pages.get (p.first + k)).map fun m =>
        if (x.files.filter (x.stillMapsIn p)).any (x.stillMaps · (p.first + k)) ||
          x.asLoaded (p.first + k) then m
        else { m with frame := x.nextFrame + (p.first + k) - p.first }).any
          (·.frame == x.nextFrame + k) && !x.anonymousAt (p.first + k)) = [] := by
    refine List.filter_eq_nil_iff.2 fun k small => ?_
    have ⟨m, mapped, high⟩ := above (p.first + k) (contains_iff.2 (by
      have := List.mem_range.1 small
      omega))
    simp [(l.anonymous mapped high).1]
  let page := fun i => (x.pages.get i).map fun m =>
    if (x.files.filter (x.stillMapsIn p)).any (x.stillMaps · i) || x.asLoaded i then m
    else { m with frame := x.nextFrame + i - p.first }
  let y := updatePages p (fun i _ => page i) x
  have e : zeroPages p x = renewed x y.pages (x.nextFrame + p.count) y.runEnds y.resident := by
    rw [zeroPages]
    simp only [stack, sealed]
    rfl
  refine ⟨_, _, _, e, fun i => (get_steps (f := fun i _ => page i)).trans ?_⟩
  by_cases inside : p.contains i = true
  · have ⟨m, mapped, high⟩ := above i inside
    simp [page, inside, mapped, l.files, (l.anonymous mapped high).2.2]
  · simp [inside]

theorem startDiscard_eq {b : Nat} {x : MmState} (l : Bounded b x) {p : PageRange} (more : p.count ≠ 0)
    (above : Above b x p) : ∃ pages ends resident,
      startDiscard p x = renewed x pages (x.nextFrame + p.count) ends resident ∧
      ∀ i, pages.get i = if p.contains i then
        (x.pages.get i).map fun m => { m with
          frame := x.nextFrame + i - p.first
          state := if [PageState.normal, .lazyFree].contains m.state then .discarding m.frame
            else m.state }
        else x.pages.get i := by
  let state := fun (i : Nat) (m : UserPage) =>
    if (x.files.filter fun v => v.tracksFile && x.stillMapsIn p v).any (x.stillMaps · i)
      || ![PageState.normal, .lazyFree].contains m.state then m.state
    else if x.asLoaded i then if x.alwaysReadOnly i then m.state else .lost
    else if x.anonymousAt i || x.isStack i then .discarding m.frame
    else .inTransition
  let z := editPages p (fun i m => { m with state := state i m }) x
  have pages (i) : z.pages.get i = if p.contains i then
      (x.pages.get i).map fun m => { m with state := state i m } else x.pages.get i :=
    get_steps (f := fun i => Option.map fun m : UserPage => { m with state := state i m })
  have above' : Above b z p := fun i inside =>
    have ⟨m, mapped, high⟩ := above i inside
    ⟨{ m with state := state i m }, by rw [pages, ite_eq_left inside, mapped]; rfl, high⟩
  have ⟨_, _, _, e, got⟩ := zeroPages_eq (x := z) ⟨l.files, l.shared, l.immovable, l.initial, l.stack⟩
    more above'
  refine ⟨_, _, _, e, fun i => (got i).trans ?_⟩
  rw [pages]
  by_cases inside : p.contains i = true
  · have ⟨m, mapped, high⟩ := above i inside
    have ⟨anonymous, _, loaded⟩ := l.anonymous mapped high
    simp only [inside, mapped, ite_true, Option.map_some, Option.some.injEq]
    congr 1
    simp only [state, l.files, List.filter_nil, List.any_nil, Bool.false_or, anonymous, loaded,
      Bool.true_or, ite_true, Bool.false_eq_true, ite_false, Bool.not_eq_true']
    cases [PageState.normal, .lazyFree].contains m.state <;> rfl
  · simp [inside]

/-- **What giving pages back does to them**: each gets a new frame, and is `normal` again. -/
theorem discard_eq {b : Nat} {x : MmState} (l : Bounded b x) {p : PageRange} (more : p.count ≠ 0)
    (grown : b ≤ x.nextFrame)
    (above : ∀ i, p.contains i = true → ∃ m, x.pages.get i = some m ∧ b ≤ m.frame ∧ m.state = .normal) :
    ∃ pages ends resident, endDiscard p (startDiscard p (startDiscard p x)) =
        renewed x pages (x.nextFrame + p.count + p.count) ends resident ∧
      ∀ i, pages.get i = if p.contains i then (x.pages.get i).map fun m =>
          { m with frame := x.nextFrame + p.count + i - p.first, state := .normal }
        else x.pages.get i := by
  have ⟨pages, ends, resident, e, got⟩ := startDiscard_eq l more fun i inside =>
    have ⟨m, mapped, high, _⟩ := above i inside
    ⟨m, mapped, high⟩
  have ⟨pages', ends', resident', e', got'⟩ := startDiscard_eq
    (l.renewed pages (x.nextFrame + p.count) ends resident) more fun i inside => by
      have ⟨m, mapped, _, _⟩ := above i inside
      refine ⟨_, (got i).trans (by rw [ite_eq_left inside, mapped]; rfl), ?_⟩
      have := (contains_iff.1 inside).1
      show b ≤ x.nextFrame + i - p.first
      omega
  rw [e, e']
  refine ⟨_, _, _, rfl, fun i => (get_steps
    (f := fun _ => Option.map fun m : UserPage => { m with state := m.state.settled })).trans ?_⟩
  show (if _ then (pages'.get i).map _ else pages'.get i) = _
  rw [got']
  show (if _ then (if _ then (pages.get i).map _ else pages.get i).map _ else
    if _ then (pages.get i).map _ else pages.get i) = _
  rw [got]
  by_cases inside : p.contains i = true
  · have ⟨m, mapped, _, normal⟩ := above i inside
    simp only [inside, mapped, ite_true, Option.map_some, normal]
    rfl
  · simp [inside]

section
variable {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {v : View interface State} {p : PageRange}

theorem Linked.bounded (l : Linked B input v) : Bounded B.frames v.kernel.mm :=
  ⟨l.private'.1, l.private'.2, l.loaded.1, l.loaded.2.1, l.loaded.2.2⟩

/-- Each page of `p` is one that `mmap` gave the process. -/
def Given (B : Base f p0) (x : State) (p : PageRange) : Prop :=
  ∀ i, p.contains i = true → B.pages.get i = none ∧ ∃ m, x.pages.get i = some m ∧ IsNew B.frames m

/-- The state after the pages of `p` are given back. -/
def discarded (p : PageRange) (v : View interface State) : View interface State :=
  { v with kernel := onMm (fun x => endDiscard p (startDiscard p (startDiscard p x))) v.kernel }

/-- **The pages of `p` have new frames**, in order. The kernel takes frames for them twice, and the second ones stay.
-/
theorem Linked.discarded (l : Linked B input v) (quiet : Quiet v.kernel B.thread) (more : p.count ≠ 0)
    (given : Given B v.kernel p) :
    Refilled B input v p (v.kernel.nextFrame + p.count) (Agree.discarded p v) := by
  have ⟨pages, ends, resident, e, got⟩ := discard_eq l.bounded more l.grown fun i inside =>
    have ⟨_, m, mapped, new⟩ := given i inside
    ⟨m, mapped, new.2, congrArg UserPage.state new.1⟩
  have e : Agree.discarded p v = { v with kernel := onMm (fun x => furnished x pages
      (v.kernel.nextFrame + p.count + p.count) x.locked
      { x with runEnds := ends, resident := resident }) v.kernel } := by
    simp only [Agree.discarded, onMm, e]
    rfl
  rw [e]
  refine l.refilled quiet (Nat.le_add_right _ _) (Nat.le_refl _) (fun i inside => ?_)
    l.unlocked.2.1 fun i => (got i).trans ?_
  · have ⟨old, m, mapped, _⟩ := given i inside
    have := l.used i m mapped
    exact ⟨old, this.1, this.2.1⟩
  · by_cases inside : p.contains i = true
    · have ⟨_, m, mapped, new⟩ := given i inside
      rw [ite_eq_left inside, ite_eq_left inside, mapped, new.1]
      show some (UserPage.mk _ _ _ _ _) = _
      rw [Nat.add_sub_assoc (contains_iff.1 inside).1]
    · rw [ite_eq_right inside, ite_eq_right inside]
end

/-! ## The same in Doppio's memory -/

theorem page_start {a : U64} (fine : misaligned a = false) : a.toNat % 4096 = 0 := by
  have : a.field 0 12 = 0 := by simpa [misaligned] using fine
  simpa [Bits.field, Bits.slice, Bits.zext, Bits.toNat] using this

theorem Mapped.byte {d : DataMem} {a : BitVec 64} {n k : Nat} (mapped : Mapped d a n) (small : k < n) :
    a + BitVec.ofNat 64 k ∈ d := by
  refine mapped _ ?_
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) small

section
variable {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {v : View interface State} {d : DataMem} {a size : BitVec 64}

theorem clip_count : (v.kernel.clip (.of a size)).count * 4096 ≤ pageUp size.toNat := by
  have : (v.kernel.clip (.of a size)).count ≤ (size.toNat + 4096 - 1) / 4096 := Nat.min_le_left _ _
  unfold pageUp
  omega

/-- The pages behind mapped bytes that were not there at the start came from `mmap`. -/
theorem Linked.given (l : Linked B input v) (mapped : Mapped d a (pageUp size.toNat))
    (held : ∀ x : BitVec 64, x ∈ d →
      x.toNat < 2 ^ 47 ∧ ∃ a, v.kernel.space.lookup .read x.toNat = some a)
    (own : Doppio.BlockIn (Doppio.Own p0) a (pageUp size.toNat)) :
    Given B v.kernel (v.kernel.clip (.of a size)) := by
  intro i inside
  have inside := contains_iff.1 inside
  have count := clip_count (v := v) (a := a) (size := size)
  have first : (v.kernel.clip (.of a size)).first = a.toNat / 4096 := rfl
  rw [first] at inside
  have small : (i - a.toNat / 4096) * 4096 < pageUp size.toNat := by omega
  have ⟨_, _, found⟩ := held _ (Mapped.byte mapped small)
  have ⟨m, there, old, new, _⟩ := l.own found (own _ small)
  have flat := no_wrap (fun k small => (held _ (Mapped.byte mapped small)).1) _ small
  have page : (a + BitVec.ofNat 64 ((i - a.toNat / 4096) * 4096)).toNat / pageBytes = i := by
    rw [flat]
    unfold pageBytes
    omega
  rw [page] at there old
  exact ⟨old, m, there, new⟩

/-- **Doppio's memory after the call**: zeros in the pages that were given back. -/
theorem changed_memory {q : PageRange} {n : Nat} (mapped : Mapped d a n)
    (low : ∀ x : BitVec 64, x ∈ d → x.toNat < 2 ^ 47) (fine : misaligned a = false)
    (first : q.first = a.toNat / 4096) (count : q.count * 4096 ≤ n) :
    ∃ d' : DataMem, ChangedIn d a n d' ∧ ∀ x : BitVec 64, d'[x]? =
      if q.contains (x.toNat / pageBytes) then some 0 else d[x]? := by
  have start : a.toNat = q.first * 4096 := by
    have : a.toNat % 4096 = 0 := page_start fine
    omega
  have top : q.count * 4096 = 0 ∨ a.toNat + q.count * 4096 ≤ 2 ^ 47 := by
    by_cases none : q.count * 4096 = 0
    · exact .inl none
    · have small : q.count * 4096 - 1 < n := by omega
      have := low _ (Mapped.byte mapped small)
      rw [no_wrap (fun k small => low _ (Mapped.byte mapped small)) _ small] at this
      omega
  have zeros := zeros_written start top d
  have outside (x : BitVec 64) (out : ¬ (x - a).toNat < q.count * 4096) := (zeros x).trans
    (ite_eq_right fun yes => out ((in_range start top x).1 yes))
  refine ⟨_, ⟨fun x => ?_, fun x out => outside x (by omega)⟩, zeros⟩
  by_cases inside : (x - a).toNat < q.count * 4096
  · exact ⟨fun _ => mapped x (by omega), fun there => ConLecheX86.Start.mem_storeBytes there⟩
  · rw [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.mem_iff_isSome_getElem?, outside x inside]
end

end Agree
