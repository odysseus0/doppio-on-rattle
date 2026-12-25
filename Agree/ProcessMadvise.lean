module

public import Agree.ProcessKernelCalls
public import Doppio.Start.Mem

/-!
# `madvise`

Doppio advises huge pages (advice 14), which changes nothing that the process sees, and gives pages
back (advice 4, `MADV_DONTNEED`). For the second, Rattle's kernel gives each page a new frame, which
holds zeros. The pages must be ones that `mmap` gave: `CallFacts` says that they are mapped, and
`kernelTouch` that they were not mapped at the start.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel pageUp ChangedIn Mapped)

/-! ## Changes to a range of pages -/

section
variable {α : Type}

theorem get_foldl {f : Nat → α → α} {i : Nat} : ∀ {l : List Nat} {t : X86.Table Nat α}, l.Nodup →
    (l.foldl (fun t k => t.set k (f k (t.get k))) t).get i =
      if i ∈ l then f i (t.get i) else t.get i
  | [], _, _ => by simp
  | k :: l, t, once => by
    have ⟨out, once⟩ := List.nodup_cons.1 once
    rw [List.foldl_cons, get_foldl once, Table.get_set']
    by_cases h : i = k
    · subst h
      simp [out]
    · simp [h]

theorem mem_toList {p : PageRange} {i : Nat} : i ∈ p.toList ↔ p.contains i = true := by
  simp only [PageRange.contains, Bool.and_eq_true, leb_iff, ltb_iff, List.mem_range'_1]

theorem contains_iff {p : PageRange} {i : Nat} :
    p.contains i = true ↔ p.first ≤ i ∧ i < p.first + p.count := by
  simp only [PageRange.contains, Bool.and_eq_true, leb_iff, ltb_iff]

theorem get_steps {p : PageRange} {f : Nat → α → α} {t : X86.Table Nat α} {i : Nat} :
    (p.toList.foldl (fun t k => t.set k (f k (t.get k))) t).get i =
      if p.contains i then f i (t.get i) else t.get i := by
  rw [get_foldl List.nodup_range']
  simp only [mem_toList]
end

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
    ⟨{ m with state := state i m }, by rw [pages, if_pos inside, mapped]; rfl, high⟩
  have ⟨_, _, _, e, got⟩ := zeroPages_eq (x := z) ⟨l.files, l.shared, l.immovable, l.initial, l.stack⟩
    more above'
  refine ⟨_, _, _, e, fun i => (got i).trans ?_⟩
  rw [pages]
  by_cases inside : p.contains i = true
  · have ⟨m, mapped, high⟩ := above i inside
    have ⟨anonymous, _, loaded⟩ := l.anonymous mapped high
    simp only [inside, mapped, if_true, Option.map_some, Option.some.injEq]
    congr 1
    simp only [state, l.files, List.filter_nil, List.any_nil, Bool.false_or, anonymous, loaded,
      Bool.true_or, if_true, Bool.false_eq_true, if_false, Bool.not_eq_true']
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
      refine ⟨_, (got i).trans (by rw [if_pos inside, mapped]; rfl), ?_⟩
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
    simp only [inside, mapped, if_true, Option.map_some, normal]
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

/-- `v` with other pages, as `renewed`. -/
def repaged (v : View interface State) (pages : PageMap) (next : Nat) (ends : List Nat)
    (resident : Nat) : View interface State :=
  { v with kernel := onMm (fun x => renewed x pages next ends resident) v.kernel }

/-- The pages of `p` have new frames, in order. -/
theorem Linked.discarded_pages (l : Linked B input v) (more : p.count ≠ 0)
    (given : Given B v.kernel p) : ∃ pages ends resident,
      Agree.discarded p v =
        repaged v pages (v.kernel.nextFrame + p.count + p.count) ends resident ∧
      ∀ i, pages.get i = if p.contains i then
        some ⟨v.kernel.nextFrame + p.count + (i - p.first), true, true, false, .normal⟩
        else v.kernel.pages.get i := by
  have ⟨pages, ends, resident, e, got⟩ := discard_eq l.bounded more l.grown fun i inside =>
    have ⟨_, m, mapped, new⟩ := given i inside
    ⟨m, mapped, new.2, congrArg UserPage.state new.1⟩
  refine ⟨pages, ends, resident, ?_, fun i => (got i).trans ?_⟩
  · simp only [Agree.discarded, repaged, onMm, e]
  · by_cases inside : p.contains i = true
    · have ⟨_, m, mapped, new⟩ := given i inside
      have := (contains_iff.1 inside).1
      rw [if_pos inside, if_pos inside, mapped, new.1]
      show some (UserPage.mk _ _ _ _ _) = _
      rw [Nat.add_sub_assoc this]
    · rw [if_neg inside, if_neg inside]

/-- **The invariant again.** -/
theorem Linked.discarded (l : Linked B input v) (more : p.count ≠ 0)
    (given : Given B v.kernel p) : Linked B input (Agree.discarded p v) := by
  have ⟨pages, ends, resident, e, got⟩ := l.discarded_pages more given
  rw [e]
  have cases_ (i m) (mapped : pages.get i = some m) : (p.contains i = true ∧
      m = ⟨v.kernel.nextFrame + p.count + (i - p.first), true, true, false, .normal⟩) ∨
      (p.contains i = false ∧ v.kernel.pages.get i = some m) := by
    rw [got] at mapped
    cases inside : p.contains i with
    | true => exact .inl ⟨rfl, (Option.some.inj (by simpa [inside] using mapped)).symm⟩
    | false => exact .inr ⟨rfl, by simpa [inside] using mapped⟩
  refine { l with used := ?_, kept := ?_, new := ?_, grown := ?_, zeros := ?_ }
  · intro i m mapped
    show 0 < i ∧ i + 1 < userPages ∧ m.frame < v.kernel.nextFrame + p.count + p.count
    rcases cases_ i m mapped with ⟨inside, rfl⟩ | ⟨_, mapped⟩
    · have ⟨_, m, mapped, _⟩ := given i inside
      have low := l.used i m mapped
      have := contains_iff.1 inside
      refine ⟨low.1, low.2.1, ?_⟩
      show v.kernel.nextFrame + p.count + (i - p.first) < _
      omega
    · have := l.used i m mapped
      omega
  · intro i m mapped
    refine (got i).trans ?_
    rw [if_neg fun inside => absurd ((given i inside).1.symm.trans mapped) nofun]
    exact l.kept i m mapped
  · intro i m mapped old
    rcases cases_ i m mapped with ⟨inside, rfl⟩ | ⟨_, mapped⟩
    · refine ⟨rfl, ?_⟩
      have := l.grown
      show B.frames ≤ v.kernel.nextFrame + p.count + (i - p.first)
      omega
    · exact l.new i m mapped old
  · have := l.grown
    show B.frames ≤ v.kernel.nextFrame + p.count + p.count
    omega
  · intro a high
    refine l.zeros a (Nat.le_trans (Nat.mul_le_mul_right _ ?_) high)
    show v.kernel.nextFrame ≤ v.kernel.nextFrame + p.count + p.count
    omega

theorem Linked.discarded_quiet (l : Linked B input v) (more : p.count ≠ 0)
    (given : Given B v.kernel p) (quiet : Quiet v.kernel B.thread) :
    Quiet (Agree.discarded p v).kernel B.thread := by
  have ⟨pages, ends, resident, e, got⟩ := l.discarded_pages more given
  rw [e]
  exact { quiet with }
/-- Where an address now leads: in the range to a new frame, and elsewhere where it did. -/
theorem Linked.discarded_lookup (l : Linked B input v) (more : p.count ≠ 0)
    (given : Given B v.kernel p) {kind : AccessKind} {la a : Nat}
    (found : (Agree.discarded p v).kernel.space.lookup kind la = some a) :
    (p.contains (la / pageBytes) = true ∧ a = (v.kernel.nextFrame + p.count +
        (la / pageBytes - p.first)) * pageBytes + la % pageBytes) ∨
      (p.contains (la / pageBytes) = false ∧ v.kernel.space.lookup kind la = some a) := by
  have ⟨pages, ends, resident, e, got⟩ := l.discarded_pages more given
  rw [e] at found
  have ⟨m, mapped, allowed, at_⟩ := held_of found
  have mapped := (got _).symm.trans mapped
  cases inside : p.contains (la / pageBytes) with
  | true =>
    rw [if_pos inside] at mapped
    cases mapped
    exact .inl ⟨rfl, at_.symm⟩
  | false =>
    rw [if_neg (by simp [inside])] at mapped
    exact .inr ⟨rfl, at_ ▸ lookup_held mapped allowed⟩

theorem Linked.lookup_out (l : Linked B input v) (more : p.count ≠ 0)
    (given : Given B v.kernel p) {kind : AccessKind} {la a : Nat}
    (out : p.contains (la / pageBytes) = false) (found : v.kernel.space.lookup kind la = some a) :
    (Agree.discarded p v).kernel.space.lookup kind la = some a := by
  have ⟨pages, ends, resident, e, got⟩ := l.discarded_pages more given
  have ⟨m, mapped, allowed, at_⟩ := held_of found
  rw [e, ← at_]
  exact lookup_held ((got _).trans (by rw [if_neg (by simp [out])]; exact mapped)) allowed

theorem Linked.lookup_in (l : Linked B input v) (more : p.count ≠ 0)
    (given : Given B v.kernel p) {kind : AccessKind} {la : Nat}
    (inside : p.contains (la / pageBytes) = true) (data : kind = .read ∨ kind = .write) :
    (Agree.discarded p v).kernel.space.lookup kind la = some ((v.kernel.nextFrame + p.count +
        (la / pageBytes - p.first)) * pageBytes + la % pageBytes) := by
  have ⟨pages, ends, resident, e, got⟩ := l.discarded_pages more given
  rw [e]
  have mapped := (got _).trans (if_pos inside)
  have allowed : (UserPage.mk (v.kernel.nextFrame + p.count + (la / pageBytes - p.first)) true true
      false .normal).promised.allows kind = true := by rcases data with rfl | rfl <;> rfl
  generalize v.kernel.nextFrame + p.count + p.count = next
  have found := lookup_held (x := (repaged v pages next ends resident).kernel) mapped allowed
  exact found

theorem Linked.discarded_apart (l : Linked B input v) (more : p.count ≠ 0)
    (given : Given B v.kernel p) (apart : v.kernel.space.Apart) :
    (Agree.discarded p v).kernel.space.Apart := by
  intro kind kind' la la' a found found'
  rcases l.discarded_lookup more given found with ⟨inside, e⟩ | ⟨out, found⟩ <;>
    rcases l.discarded_lookup more given found' with ⟨inside', e'⟩ | ⟨out', found'⟩
  · have := contains_iff.1 inside
    have := contains_iff.1 inside'
    unfold pageBytes at *
    omega
  · have := (l.reach found').1
    unfold pageBytes at *
    omega
  · have := (l.reach found).1
    unfold pageBytes at *
    omega
  · exact apart _ _ _ _ _ found found'

/-- **The memory again**: the range holds zeros, and the rest is as it was. -/
theorem Linked.discarded_mem (l : Linked B input v) (more : p.count ≠ 0)
    (given : Given B v.kernel p) {W : BitVec 64 → Prop} {d d' : DataMem} {s s' : WpEnv}
    (old : MemRel s W d v.mem) (space : s.space = v.kernel.space)
    (rights_ : s.footprint = rights B.pages.space)
    (space' : s'.space = (Agree.discarded p v).kernel.space)
    (rights' : s'.footprint = rights B.pages.space)
    (domain : ∀ x, x ∈ d' → x ∈ d)
    (cleared : ∀ (x : BitVec 64) (b : UInt8), p.contains (x.toNat / pageBytes) = true → d'[x]? = some b → b = 0)
    (rest : ∀ x : BitVec 64, p.contains (x.toNat / pageBytes) = false → d'[x]? = d[x]?) :
    MemRel s' W d' v.mem where
  low la held := old.low la (domain la held)
  read la b held := by
    rw [space', rights']
    cases inside : p.contains (la.toNat / pageBytes) with
    | true =>
      refine ⟨_, l.lookup_in more given inside (.inl rfl), trivial, ?_⟩
      rw [cleared la b inside held]
      refine l.zeros _ ?_
      unfold pageBytes
      omega
    | false =>
      have ⟨a, found, _, value⟩ := old.read la b (rest la inside ▸ held)
      exact ⟨a, l.lookup_out more given inside (space ▸ found), trivial, value⟩
  write la held allowed := by
    rw [space', rights']
    cases inside : p.contains (la.toNat / pageBytes) with
    | true =>
      refine ⟨_, l.lookup_in more given inside (.inl rfl), l.lookup_in more given inside (.inr rfl),
        B.writable ?_⟩
      have := l.grown
      unfold pageBytes
      omega
    | false =>
      have ⟨a, found, found', writable⟩ := old.write la (domain la held) allowed
      exact ⟨a, l.lookup_out more given inside (space ▸ found),
        l.lookup_out more given inside (space ▸ found'), rights_ ▸ writable⟩

end

/-! ## Following the code of `madvise`

After each step that ends the call, with an error or not, the same `R` holds. -/

theorem find_spec {test : Nat → Bool} : ∀ {count page : Nat},
    page ≤ findFrom test page count ∧ findFrom test page count ≤ page + count ∧
      (findFrom test page count < page + count → test (findFrom test page count) = true) ∧
      ∀ i, page ≤ i → i < findFrom test page count → test i = false
  | 0, page => ⟨Nat.le_refl _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun i low high =>
      absurd (Nat.lt_of_le_of_lt low high) (Nat.lt_irrefl _)⟩
  | count + 1, page => by
    unfold findFrom
    cases h : test page with
    | true =>
      simp only [if_true]
      exact ⟨Nat.le_refl _, by omega, fun _ => h, fun i low high => by omega⟩
    | false =>
      have ⟨low, high, stops, before⟩ := find_spec (test := test) (count := count) (page := page + 1)
      simp only [Bool.false_eq_true, if_false]
      refine ⟨by omega, by omega, fun small => stops (by omega), fun i from_ below => ?_⟩
      by_cases e : i = page
      · exact e ▸ h
      · exact before i (by omega) below

theorem find_none {test : Nat → Bool} {p : PageRange} (none : ∀ i, p.contains i = true → test i = false) :
    p.find test = p.stop := by
  have ⟨low, high, stops, _⟩ := find_spec (test := test) (count := p.count) (page := p.first)
  refine Nat.le_antisymm high (Nat.not_lt.1 fun small => ?_)
  exact absurd ((none _ (contains_iff.2 ⟨low, small⟩)).symm.trans (stops small)) nofun

section
variable {ω : Type} {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {S : Scope} {v : View interface State} {R : View interface State → Prop}

variable (fp W goal i S R) in
/-- The code runs to the end, and `R` holds then, whether it fails or not. -/
abbrev Steps {α : Type} (c : M α) (v : View interface State) : Prop :=
  Runs fp W goal i S Undisturbed c v (fun _ y => R y) fun _ y => R y

theorem Runs.demanded {ok : Bool} {P : Unit → View interface State → Prop}
    {E : Errno → View interface State → Prop} {I : State → Prop} (holds : ok = true) (rest : P () v) :
    Runs fp W goal i S I (Linux.demand ok) v P E := by rw [holds]; exact rest

theorem steps_onPages {a size : U64} {c : PageRange → M Unit} (calm : Undisturbed v.kernel) (now : R v)
    (body : (v.kernel.clip (.of a size)).count ≠ 0 → misaligned a = false →
      Steps fp W goal i S R (c (v.kernel.clip (.of a size))) v) :
    Steps fp W goal i S R (onPages a size c) v := by
  refine Runs.failIf (fun _ => now) fun fine => ?_
  refine Runs.get calm ?_
  have last (y) (now : R y) : Steps fp W goal i S R
      (failIf ((v.kernel.clip (.of a size)).count != (PageRange.of a size).count) ENOMEM) y := by
    cases h : (v.kernel.clip (.of a size)).count != (PageRange.of a size).count <;> exact now
  refine Runs.when (fun some => ?_) fun _ => last v now
  refine Runs.bind (Runs.mono (fun _ y now => last y now) (fun _ _ now => now)
    (body (by simpa using some) (Bool.or_eq_false_iff.1 fine).1))

theorem steps_untilRefused {may must : PageTest} {c : PageRange → M Unit} {p : PageRange}
    (calm : Undisturbed v.kernel) (now : R v) (calms : ∀ y, R y → Undisturbed y.kernel)
    (mayNot : ∀ i, p.contains i = true → may v.kernel.mm i = false)
    (mustNot : ∀ i, p.contains i = true → must v.kernel.mm i = false)
    (body : ∀ first, p.contains first = true → v.kernel.surelyFree first = false →
      (∀ i, p.first ≤ i → i < first → v.kernel.surelyFree i = true) →
      (PageRange.span first p.stop).valid = true ∧
        Steps fp W goal i S R (c (.span first p.stop)) v) :
    Steps fp W goal i S R (untilRefused may must c p) v := by
  have stop (n) : min ((p.drop n).find (may v.kernel.mm)) (p.find (must v.kernel.mm)) = p.stop ∨
      0 < n := by
    cases n with
    | succ n => exact .inr (Nat.succ_pos n)
    | zero =>
      have : (p.drop 0).find (may v.kernel.mm) = p.stop := find_none mayNot
      exact .inl (by rw [this, find_none mustNot, Nat.min_self])
  have quiet : p.toList.any (may v.kernel.mm) = false :=
    List.any_eq_false.2 fun i member => by simp [mayNot i (mem_toList.1 member)]
  have last (y) (now : R y) : Steps fp W goal i S R ((failIf (p.stop != p.stop) EINVAL).bind fun _ =>
      failAtHole v.kernel.mm p p) y := by
    refine Runs.failIf (fun _ => now) fun _ => ?_
    unfold failAtHole
    cases p.toList.any fun page => (v.kernel.pages.get page).isNone with
    | false => exact now
    | true =>
      refine Runs.choose (c := .chance .countsAsMapped) (calms y now) fun answer _ => ?_
      cases h : p.toList.any v.kernel.surelyFree || !answer <;> exact now
  refine Runs.getMm calm (Runs.choose calm fun passed allowed => ?_)
  rw [quiet] at allowed
  have zero : passed = 0 := Nat.le_zero.1 (leb_iff.1 allowed)
  subst zero
  rw [(stop 0).resolve_right (Nat.lt_irrefl 0)]
  have ⟨low, high, stops, before⟩ := find_spec (test := (!v.kernel.surelyFree ·)) (count := p.count)
    (page := p.first)
  refine Runs.when (fun small => ?_) fun _ => last v now
  have small := ltb_iff.1 small
  have ⟨valid, steps⟩ := body _ (contains_iff.2 ⟨low, small⟩) (by simpa using stops small)
    fun i from_ below => by simpa using before i from_ below
  refine Runs.bind (Runs.demand valid (Runs.mono (fun _ y now => last y now) (fun _ _ now => now) steps))
end

/-! ## Advice 14: huge pages -/

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface} {S : Scope} {i j : Nat}
  {v y : View interface State}

/-- What a question to the allocator leaves as it was. -/
structure Slight (B : Base f p0) (input : Option Input) (v y : View interface State) : Prop where
  link : Linked B input y
  quiet : Quiet y.kernel B.thread
  pages : y.kernel.pages = v.kernel.pages
  mem : y.mem = v.mem

theorem Slight.calm (s : Slight B input v y) : Undisturbed y.kernel :=
  ⟨s.link.calm.2.2.2, s.link.calm.2.2.1⟩

/-- Handing over nothing changes only the record of the allocator and what is known of splits. -/
theorem handOver_nothing {cause : SyscallArgs} {p : PageRange} {t : Settlement} {x : MmState} :
    ∃ seam history, Runs.handOver (fun _ => .modify cause p) (fun _ x => x) t x =
      { x with stack.seam := seam, allocHistory := history } := by
  have lift : liftStack (AllocRequest.modify cause p).removed.contains x = x := by
    refine if_pos (Bool.or_eq_true_iff.2 (.inl ?_))
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.2 fun yes => Nat.not_lt_zero _ (contains_iff.1 yes).2
  have given : (t.pages.map fun _ => liftStack (AllocRequest.modify cause p).removed.contains x).getD x
      = x := by
    cases t.pages
    · rfl
    · exact lift
  have e : Runs.handOver (fun _ => .modify cause p) (fun _ x => x) t x =
      { splitStack (AllocRequest.modify cause p).splits x with
        allocHistory := (.modify cause p, t.pages) :: x.allocHistory } := by
    unfold Runs.handOver
    simp only [given]
  exact ⟨_, _, e⟩

theorem Slight.ask (s : Slight B input v y) (told : ∀ trace, goal.allowed trace)
    {cause : SyscallArgs} {p : PageRange} {usual : Errno} {others : List Errno} :
    Steps fp W goal i S (Slight B input v)
      (grantOrFail .any (.modify cause p) usual others fun x => x) y := by
  refine Runs.allocate s.calm s.link.private'.1 told fun choice t z _ e => ?_
  have ⟨seam, history, same⟩ := handOver_nothing (cause := cause) (p := p) (t := t) (x := y.kernel.mm)
  have now : Slight B input v z := by
    subst e
    show Slight B input v { y with kernel := { y.kernel with mm := _ } }
    rw [same]
    exact ⟨{ s.link with }, { s.quiet with }, s.pages, s.mem⟩
  refine ⟨now.calm, fun _ _ => now, fun _ => now, fun error _ _ => ?_⟩
  refine ⟨now.link.noted (input' := input) ?_, now.quiet, now.pages, now.mem⟩
  cases input <;> rfl

theorem huge_steps (s : Slight B input v y) (told : ∀ trace, goal.allowed trace)
    {cause : SyscallArgs} {a size : U64} :
    Steps fp W goal i S (Slight B input v) (madvise .any cause j a size 14#64) y := by
  show Steps fp W goal i S (Slight B input v) ((failIf (misaligned a) EINVAL).bind fun _ =>
    (grantOrFail .any (.modify cause nowhere) EINVAL [] fun x => x).bind fun _ =>
      onPages a size (untilRefused never never (setAdvice .any cause [EINVAL] fun x => x))) y
  refine Runs.failIf (fun _ => s) fun _ => ?_
  refine Runs.bind (Runs.mono (fun _ y s => ?_) (fun _ _ s => s) (s.ask told))
  refine steps_onPages s.calm s fun some _ => ?_
  refine steps_untilRefused s.calm s (fun _ s => s.calm) (fun _ _ => rfl) (fun _ _ => rfl)
    fun first inside used before => ⟨?_, ?_⟩
  · have low : 0 < first := by
      refine Nat.pos_of_ne_zero fun e => ?_
      subst e
      refine absurd (s.link.free (p := 0) ?_ (by decide)) (by simp [used])
      cases h : y.kernel.pages.get 0 with
      | none => rfl
      | some m => exact absurd (s.link.used _ m h).1 (Nat.lt_irrefl 0)
    have inside := contains_iff.1 inside
    have top : (y.kernel.clip (.of a size)).stop < maxPages := by
      have : y.kernel.spacePages ≤ maxPages := by
        unfold State.spacePages
        split <;> decide
      have : (y.kernel.clip (.of a size)).count ≤ y.kernel.spacePages - 1 -
        (y.kernel.clip (.of a size)).first := Nat.min_le_right _ _
      show (y.kernel.clip (.of a size)).first + (y.kernel.clip (.of a size)).count < _
      omega
    refine Bool.and_eq_true_iff.2 ⟨ltb_iff.2 low, ltb_iff.2 ?_⟩
    show first + (_ - first) < _
    have : first < (y.kernel.clip (.of a size)).stop := inside.2
    omega
  · refine Runs.getMm s.calm ?_
    exact s.ask told
end

/-! ## Advice 4: pages given back -/

/-- Both while pages are being given back and before, they are `discardable`. -/
theorem Bounded.discardable {b : Nat} {x : MmState} (l : Bounded b x) {p : PageRange}
    (above : ∀ i, p.contains i = true →
      ∃ m, x.pages.get i = some m ∧ b ≤ m.frame ∧ m.state ≠ .guarding) : x.discardable p = true := by
  refine List.all_eq_true.2 fun i member => ?_
  have ⟨m, mapped, high, free⟩ := above i (mem_toList.1 member)
  simp [mapped, free, (l.anonymous mapped high).1]

theorem twice_discardable {b : Nat} {x : MmState} (l : Bounded b x) {p : PageRange}
    (more : p.count ≠ 0) (grown : b ≤ x.nextFrame)
    (above : ∀ i, p.contains i = true → ∃ m, x.pages.get i = some m ∧ b ≤ m.frame ∧ m.state = .normal) :
    (startDiscard p (startDiscard p x)).discardable p = true := by
  have ⟨pages, ends, resident, e, got⟩ := startDiscard_eq l more fun i inside =>
    have ⟨m, mapped, high, _⟩ := above i inside
    ⟨m, mapped, high⟩
  have below (i) (inside : p.contains i = true) (n : Nat) (h : b ≤ n) : b ≤ n + i - p.first := by
    have := (contains_iff.1 inside).1
    omega
  have ⟨pages', ends', resident', e', got'⟩ := startDiscard_eq
    (l.renewed pages (x.nextFrame + p.count) ends resident) more fun i inside => by
      have ⟨m, mapped, _, _⟩ := above i inside
      exact ⟨_, (got i).trans (by rw [if_pos inside, mapped]; rfl), below i inside _ grown⟩
  rw [e, e']
  refine ((l.renewed _ _ _ _).renewed _ _ _ _).discardable fun i inside => ?_
  have ⟨m, mapped, _, normal⟩ := above i inside
  have first : pages.get i = _ := (got i).trans (by rw [if_pos inside, mapped])
  refine ⟨_, (got' i).trans (by rw [if_pos inside]; exact congrArg _ first),
    below i inside (x.nextFrame + p.count) (Nat.le_add_right_of_le grown), ?_⟩
  obtain ⟨_, _, _, _, state⟩ := m
  cases (normal : state = .normal)
  exact nofun

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface} {S : Scope} {i j : Nat}
  {v : View interface State}

/-- The pages of the range were given back, or nothing has changed. -/
def GivenBack (B : Base f p0) (v : View interface State) (a : U64) (p : PageRange)
    (y : View interface State) : Prop :=
  y = v ∨ (y = discarded p v ∧ misaligned a = false ∧ p.count ≠ 0 ∧ Given B v.kernel p)

theorem dontneed_steps (l : Linked B input v) {cause : SyscallArgs} {a size : U64}
    (given : Given B v.kernel (v.kernel.clip (.of a size))) :
    Steps fp W goal i S (GivenBack B v a (v.kernel.clip (.of a size)))
      (madvise .any cause j a size 4#64) v := by
  generalize e : v.kernel.clip (.of a size) = p at given
  have calm : Undisturbed v.kernel := ⟨l.calm.2.2.2, l.calm.2.2.1⟩
  show Steps fp W goal i S _ ((failIf (misaligned a) EINVAL).bind fun _ =>
    onPages a size (madviseDontneed false)) v
  refine Runs.failIf (fun _ => .inl rfl) fun _ => ?_
  refine steps_onPages calm (.inl rfl) fun more fine => ?_
  rw [e] at more ⊢
  have files : v.kernel.mm.files = [] := l.private'.1
  have above (i) (inside : p.contains i = true) :
      ∃ m, v.kernel.pages.get i = some m ∧ B.frames ≤ m.frame ∧ m.state = .normal :=
    have ⟨_, m, mapped, new⟩ := given i inside
    ⟨m, mapped, new.2, congrArg UserPage.state new.1⟩
  have spared : p.disjoint v.kernel.vdso = true := by
    refine leb_iff.2 (Nat.not_lt.1 fun meet => ?_)
    have old : v.kernel.vdso.contains (max p.first v.kernel.vdso.first) = true :=
      contains_iff.2 (by unfold PageRange.stop at meet; omega)
    have inside : p.contains (max p.first v.kernel.vdso.first) = true :=
      contains_iff.2 (by unfold PageRange.stop at meet; omega)
    rw [l.places.2] at old inside
    have ⟨m, held⟩ := Option.isSome_iff_exists.1 (B.vdsoMapped _ old)
    exact absurd ((given _ inside).1.symm.trans held) nofun
  refine Runs.bind (Runs.get calm (Runs.demanded spared ?_))
  refine Runs.getMm calm (Runs.demand (l.bounded.discardable fun i inside =>
    have ⟨m, mapped, high, normal⟩ := above i inside
    ⟨m, mapped, high, normal ▸ nofun⟩) ?_)
  refine Runs.drain calm (Runs.choose (c := .chance .fails) calm fun fails _ => ?_)
  have none_ : (if fails = true then (v.kernel.mm.files.filter (v.kernel.stillMapsIn p)).filter
      (·.tracksFile) else []) = [] := by rw [files]; cases fails <;> rfl
  simp only [none_, List.any_nil, files, List.filter_nil, Bool.false_eq_true, if_false]
  refine steps_untilRefused calm (.inl rfl) ?_ (fun i inside => ?_) (fun _ _ => rfl) ?_
  · rintro y (rfl | ⟨rfl, _, more, given⟩)
    · exact calm
    · have l := l.discarded more given
      exact ⟨l.calm.2.2.2, l.calm.2.2.1⟩
  · have ⟨m, mapped, _⟩ := above i inside
    simp [MmState.mayBeLocked, mapped, l.unlocked.2.1 i]
  · intro first inside used before
    have start : p.contains p.first = true := contains_iff.2 (by omega)
    have e : first = p.first := by
      have low := (contains_iff.1 inside).1
      refine Nat.le_antisymm (Nat.not_lt.1 fun late => ?_) low
      have ⟨m, mapped, _⟩ := above _ start
      have free := before p.first (Nat.le_refl _) late
      simp [MmState.surelyFree, MmState.surelyUnmapped, mapped] at free
    subst e
    have whole : PageRange.span p.first p.stop = p := by
      obtain ⟨first, count⟩ := p
      show PageRange.mk first (first + count - first) = _
      rw [Nat.add_sub_cancel_left]
    rw [whole]
    refine ⟨?_, ?_⟩
    · have ⟨m, mapped, _⟩ := above _ start
      have low := (l.used _ m mapped).1
      have ⟨m, mapped, _⟩ := above (p.first + p.count - 1) (contains_iff.2 (by omega))
      have high := (l.used _ m mapped).2.1
      refine Bool.and_eq_true_iff.2 ⟨ltb_iff.2 low, ltb_iff.2 ?_⟩
      show p.first + p.count < 2 ^ 44
      have : p.first + p.count - 1 + 1 < 2 ^ 35 := high
      omega
    · refine Runs.modifyMm calm (Runs.modifyMm calm (Runs.getModifyMm calm ?_))
      exact Runs.demanded (twice_discardable l.bounded more l.grown above) 
        (.inr ⟨rfl, fine, more, given⟩)
end

/-! ## Doppio's `madvise` -/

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
    ∃ d' : DataMem, ChangedIn d a n d' ∧
      (∀ (x : BitVec 64) (b : UInt8), q.contains (x.toNat / pageBytes) = true → d'[x]? = some b →
        b = 0) ∧
      ∀ x : BitVec 64, q.contains (x.toNat / pageBytes) = false → d'[x]? = d[x]? := by
  let zeros : List UInt8 := List.replicate (q.count * 4096) 0
  have flat := no_wrap fun k small => low _ (Mapped.byte mapped small)
  have top : q.count * 4096 = 0 ∨ a.toNat + q.count * 4096 ≤ 2 ^ 47 := by
    by_cases none : q.count * 4096 = 0
    · exact .inl none
    · have small : q.count * 4096 - 1 < n := by omega
      have := low _ (Mapped.byte mapped small)
      rw [flat _ small] at this
      omega
  have aligned : a.toNat % 4096 = 0 := page_start fine
  have range (x : BitVec 64) :
      q.contains (x.toNat / pageBytes) = true ↔ (x - a).toNat < q.count * 4096 := by
    have := x.isLt
    have := a.isLt
    rw [contains_iff, first, BitVec.toNat_sub]
    unfold pageBytes
    omega
  have length : zeros.length = q.count * 4096 := List.length_replicate
  have fits : zeros.length ≤ 2 ^ 64 := by omega
  have inside (x : BitVec 64) (h : (x - a).toNat < q.count * 4096) :
      (Mem.storeBytes d a zeros)[x]? = some 0 := by
    have e : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have got := ConLecheX86.Start.getElem?_storeBytes_in (m := d) (a := a) fits
      (i := (x - a).toNat) (length ▸ h)
    rw [e] at got
    exact got.trans (congrArg _ (List.getElem_replicate _))
  have outside (x : BitVec 64) (h : ¬ (x - a).toNat < q.count * 4096) :
      (Mem.storeBytes d a zeros)[x]? = d[x]? :=
    ConLecheX86.Start.getElem?_storeBytes_out fits (length ▸ h)
  refine ⟨Mem.storeBytes d a zeros, ⟨fun x => ?_, fun x h => outside x (by omega)⟩, ?_, ?_⟩
  · by_cases h : (x - a).toNat < q.count * 4096
    · exact ⟨fun _ => mapped x (by omega), fun there => ConLecheX86.Start.mem_storeBytes there⟩
    · rw [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.mem_iff_isSome_getElem?, outside x h]
  · intro x b h value
    exact (Option.some.inj ((inside x ((range x).1 h)).symm.trans value)).symm
  · exact fun x h => outside x fun yes => by simp [(range x).2 yes] at h
end

theorem madvise_wp {ω : Type} {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface}
    {i : Nat} {S : Scope} {u : UserRegs} {v : View interface State}
    {Q : UserRegs → View interface State → Prop} {R : View interface State → Prop} {a size kind : U64}
    (rdi : u.gpr.get .rdi = a) (rsi : u.gpr.get .rsi = size) (rdx : u.gpr.get .rdx = kind)
    (steps : ∀ cause, Steps fp W goal i S R (madvise .any cause i a size kind) v)
    (back : ∀ y, R y → Ready y.kernel i ∧ ∀ answer, Resumed Q (returned u answer) y) :
    KernelProgWp fp S.linux W goal i Q
      ((toWord (doSyscall .any S i u .madvise)).bind (syscallReturn i u)) [] v := by
  subst rdi rsi rdx
  refine Runs.wp (P := fun _ y => R y) (fun answer y now => finish_wp (back y now).1 rfl
    ((back y now).2 answer)) (Runs.changing (Runs.bind (steps _)))

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {args : List (List UInt8)}
  {waits : Prop} {code : List (Nat × List Byte)} {subset : InstrSet} {config : UserConfig}
  {scope : Scope} {W : World interface ω} {side : Side}
universe w

/-- **Rattle's Linux answers `madvise` as Doppio's contract admits.** -/
theorem answers_madvise (facts : ∀ t, side.calls .madvise t → CallFacts .madvise t) :
    Answers (surroundings.{w} B args waits code subset config scope W) f args p0 side .madvise := by
  intro p u v next mid _ number touch calls outcome here w rcx r11 plain entry
  have l : Linked B p.input v := here.link
  have quiet : Quiet v.kernel B.thread := here.quiet
  have held : w.gpr.get .rax = p.m.data.regs.rax.toBitVec := here.reg entry .rax
  have rdi : w.gpr.get .rdi = p.m.data.regs.rdi.toBitVec := here.reg entry .rdi
  have rsi : w.gpr.get .rsi = p.m.data.regs.rsi.toBitVec := here.reg entry .rsi
  have rdx : w.gpr.get .rdx = p.m.data.regs.rdx.toBitVec := here.reg entry .rdx
  have facts := facts _ calls
  refine call_wp (c := .madvise) nofun number held l.passes ?_
  rcases outcome with ⟨is, outcome⟩ | ⟨is, outcome⟩
  · refine madvise_wp (R := Slight B p.input v) rdi rsi (rdx.trans is)
      (fun _ => huge_steps ⟨l, quiet, rfl, rfl⟩ fun _ => trivial) fun y s => ⟨s.link.ready s.quiet,
        fun answer => here.same plain entry (outcome answer) s.quiet s.pages s.mem s.link⟩
  have mapped := facts is
  have given := l.given mapped (fun x there => here.held there) touch
  refine madvise_wp (R := GivenBack B v _ _) rdi rsi (rdx.trans is)
    (fun _ => dontneed_steps l given) ?_
  rintro y (rfl | ⟨rfl, fine, more, _⟩)
  · exact ⟨l.ready quiet, fun answer => here.same plain entry
      (outcome answer _ ⟨fun _ => .rfl, fun _ _ => rfl⟩) quiet rfl rfl l⟩
  have l' := l.discarded more given
  have quiet' := l.discarded_quiet more given quiet
  have ⟨memory, changed, cleared, rest⟩ := changed_memory mapped (fun x there => (here.held there).1)
    fine (q := v.kernel.clip (.of p.m.data.regs.rdi.toBitVec p.m.data.regs.rsi.toBitVec)) rfl clip_count
  have ⟨s, space, footprint, rel⟩ := here.memory
  exact ⟨l'.ready quiet', fun answer => here.back plain entry (outcome answer _ changed) quiet'
    (l.discarded_apart more given here.apart) (fun s' space' footprint' => l.discarded_mem more given
      rel space footprint space' footprint' (fun x => (changed.1 x).1) cleared rest)
    (fun _ _ => rfl) l'⟩
end

end Agree
