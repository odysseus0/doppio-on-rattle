module

public import Agree.Process.KernelCalls
public import Doppio.Start.Mem

/-!
# New frames for a range of pages

`mmap` and `madvise` both end with a range of pages in frames that were not in use: `mmap` for pages that were not
mapped, `madvise` for pages that the process gives back. Such frames hold zeros (`Linked.zeros`). So one account
serves both. `Refilled` says what has changed, `Linked.refilled` that the invariant holds again, and `Refilled.memory`
that the program finds zeros in the range and the bytes of before elsewhere. `Agree/Process/Pages.lean` and
`Agree/Process/Discard.lean` show that the kernel's code for the two calls does this.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc Input)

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

/-! ## New frames -/

/-- `x` with other pages, more frames in use and other locks, and with the notes of `y` about rights,
totals and mappings. -/
def furnished (x : MmState) (pages : PageMap) (next : Nat) (locked : X86.Table Nat Bool) (y : MmState) :
    MmState :=
  { x with
    pages := pages, nextFrame := next, locked := locked, forkAdvice := y.forkAdvice
    rightsExact := y.rightsExact, mapped := y.mapped, resident := y.resident
    runEnds := y.runEnds, allocHistory := y.allocHistory, stack.seam := y.stack.seam }

section
variable {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {v y : View interface State} {q : PageRange} {n : Nat}

/-- **New frames**: `y` is `v` with the pages of `q` in the frames from `n` on, which `v` does not use. The rest of
the space is as it was. -/
structure Refilled (B : Base f p0) (input : Option Input) (v : View interface State) (q : PageRange)
    (n : Nat) (y : View interface State) : Prop where
  link : Linked B input y
  quiet : Quiet y.kernel B.thread
  mem : y.mem = v.mem
  unused : v.kernel.nextFrame ≤ n
  pages : ∀ i, y.kernel.pages.get i = if q.contains i then
    some ⟨n + (i - q.first), true, true, false, .normal⟩ else v.kernel.pages.get i

/-- **The invariant again**, if no page of `q` was mapped at the start. -/
theorem Linked.refilled (l : Linked B input v) (quiet : Quiet v.kernel B.thread) {next : Nat}
    (unused : v.kernel.nextFrame ≤ n) (room : n + q.count ≤ next)
    (place : ∀ i, q.contains i = true → B.pages.get i = none ∧ 0 < i ∧ i + 1 < userPages)
    {pages : PageMap} {locked : X86.Table Nat Bool} {z : MmState}
    (unlocked : ∀ i, locked.get i = false)
    (got : ∀ i, pages.get i = if q.contains i then
      some ⟨n + (i - q.first), true, true, false, .normal⟩ else v.kernel.pages.get i) :
    Refilled B input v q n
      { v with kernel := onMm (fun x => furnished x pages next locked z) v.kernel } := by
  have cases_ (i m) (mapped : pages.get i = some m) : (q.contains i = true ∧
      m = ⟨n + (i - q.first), true, true, false, .normal⟩) ∨
      (q.contains i = false ∧ v.kernel.pages.get i = some m) := by
    rw [got] at mapped
    cases inside : q.contains i with
    | true => exact .inl ⟨rfl, (Option.some.inj (by simpa [inside] using mapped)).symm⟩
    | false => exact .inr ⟨rfl, by simpa [inside] using mapped⟩
  have grown := l.grown
  refine ⟨{ l with
    unlocked := ⟨l.unlocked.1, unlocked, l.unlocked.2.2⟩
    used := ?_, kept := ?_, new := ?_, grown := ?_, zeros := ?_ }, { quiet with }, rfl, unused, got⟩
  · intro i m mapped
    show 0 < i ∧ i + 1 < userPages ∧ m.frame < next
    rcases cases_ i m mapped with ⟨inside, rfl⟩ | ⟨_, mapped⟩
    · have := contains_iff.1 inside
      refine ⟨(place i inside).2.1, (place i inside).2.2, ?_⟩
      show n + (i - q.first) < next
      omega
    · have := l.used i m mapped
      omega
  · intro i m mapped
    refine (got i).trans ?_
    rw [ite_eq_right fun inside => absurd ((place i inside).1.symm.trans mapped) nofun]
    exact l.kept i m mapped
  · intro i m mapped old
    rcases cases_ i m mapped with ⟨inside, rfl⟩ | ⟨_, mapped⟩
    · refine ⟨rfl, ?_⟩
      show B.frames ≤ n + (i - q.first)
      omega
    · exact l.new i m mapped old
  · show B.frames ≤ next
    omega
  · intro a above
    refine l.zeros a (Nat.le_trans (Nat.mul_le_mul_right _ ?_) above)
    show v.kernel.nextFrame ≤ next
    omega

/-- Where an address now leads: in the range to a new frame, and elsewhere where it did. -/
theorem Refilled.lookup (s : Refilled B input v q n y) {kind : AccessKind} {la a : Nat}
    (found : y.kernel.space.lookup kind la = some a) :
    (q.contains (la / pageBytes) = true ∧
        a = (n + (la / pageBytes - q.first)) * pageBytes + la % pageBytes) ∨
      (q.contains (la / pageBytes) = false ∧ v.kernel.space.lookup kind la = some a) := by
  have ⟨m, mapped, allowed, at_⟩ := held_of found
  have mapped := (s.pages _).symm.trans mapped
  cases inside : q.contains (la / pageBytes) with
  | true =>
    rw [ite_eq_left inside] at mapped
    cases mapped
    exact .inl ⟨rfl, at_.symm⟩
  | false =>
    rw [ite_eq_right (by simp [inside])] at mapped
    exact .inr ⟨rfl, at_ ▸ lookup_held mapped allowed⟩

theorem Refilled.lookup_out (s : Refilled B input v q n y) {kind : AccessKind} {la a : Nat}
    (out : q.contains (la / pageBytes) = false) (found : v.kernel.space.lookup kind la = some a) :
    y.kernel.space.lookup kind la = some a := by
  have ⟨m, mapped, allowed, at_⟩ := held_of found
  rw [← at_]
  exact lookup_held ((s.pages _).trans (by rw [ite_eq_right (by simp [out])]; exact mapped)) allowed

theorem Refilled.lookup_in (s : Refilled B input v q n y) {kind : AccessKind} {la : Nat}
    (inside : q.contains (la / pageBytes) = true) (data : kind = .read ∨ kind = .write) :
    y.kernel.space.lookup kind la =
      some ((n + (la / pageBytes - q.first)) * pageBytes + la % pageBytes) := by
  have mapped := (s.pages _).trans (ite_eq_left inside)
  have allowed : (UserPage.mk (n + (la / pageBytes - q.first)) true true
      false .normal).promised.allows kind = true := by rcases data with rfl | rfl <;> rfl
  have found := lookup_held mapped allowed
  exact found

theorem Refilled.apart (s : Refilled B input v q n y) (l : Linked B input v)
    (apart : v.kernel.space.Apart) : y.kernel.space.Apart := by
  intro kind kind' la la' a found found'
  have unused := s.unused
  rcases s.lookup found with ⟨inside, e⟩ | ⟨out, found⟩ <;>
    rcases s.lookup found' with ⟨inside', e'⟩ | ⟨out', found'⟩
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

/-! ## What the program sees -/

/-- **The memory again**: `d'` has zeros in the range, and the rest is as in `d`. -/
theorem Refilled.memory (s : Refilled B input v q n y) (l : Linked B input v) {W : BitVec 64 → Prop}
    {d d' : DataMem} {e e' : WpEnv} (old : MemRel e W d v.mem) (space : e.space = v.kernel.space)
    (rights_ : e.footprint = rights B.pages.space) (space' : e'.space = y.kernel.space)
    (rights' : e'.footprint = rights B.pages.space)
    (zeros : ∀ x : BitVec 64, x ∈ d' → d'[x]? =
      if q.contains (x.toNat / pageBytes) then some 0 else d[x]?) :
    MemRel e' W d' y.mem := by
  have grown := l.grown
  have unused := s.unused
  have was (x : BitVec 64) (out : q.contains (x.toNat / pageBytes) = false) (there : x ∈ d') :
      d'[x]? = d[x]? ∧ x ∈ d := by
    have same := (zeros x there).trans (ite_eq_right (by simp [out]))
    refine ⟨same, ?_⟩
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at there ⊢
    rwa [← same]
  refine ⟨fun x there => ?_, fun x b held => ?_, fun x there allowed => ?_⟩ <;>
    cases inside : q.contains (x.toNat / pageBytes) with
    | true => ?_
    | false => ?_
  · have := (s.link.used _ _ ((s.pages _).trans (ite_eq_left inside))).2.1
    unfold pageBytes userPages at this
    omega
  · exact old.low x (was x inside there).2
  · rw [space', rights']
    refine ⟨_, s.lookup_in inside (.inl rfl), trivial, ?_⟩
    have there := Std.ExtHashMap.mem_iff_isSome_getElem?.2 (Option.isSome_iff_exists.2 ⟨b, held⟩)
    cases ((zeros x there).trans (ite_eq_left inside)).symm.trans held
    rw [s.mem]
    refine l.zeros _ ?_
    unfold pageBytes
    omega
  · rw [space', rights']
    have there := Std.ExtHashMap.mem_iff_isSome_getElem?.2 (Option.isSome_iff_exists.2 ⟨b, held⟩)
    have ⟨a, found, _, value⟩ := old.read x b ((was x inside there).1 ▸ held)
    exact ⟨a, s.lookup_out inside (space ▸ found), trivial, s.mem ▸ value⟩
  · rw [space', rights']
    refine ⟨_, s.lookup_in inside (.inl rfl), s.lookup_in inside (.inr rfl), B.writable ?_⟩
    unfold pageBytes
    omega
  · rw [space', rights']
    have ⟨a, found, found', writable⟩ := old.write x (was x inside there).2 allowed
    exact ⟨a, s.lookup_out inside (space ▸ found), s.lookup_out inside (space ▸ found'),
      rights_ ▸ writable⟩

/-- The bytes of the pages of `q`, which begin at `a`. -/
theorem in_range {a : BitVec 64} (start : a.toNat = q.first * 4096)
    (top : q.count * 4096 = 0 ∨ a.toNat + q.count * 4096 ≤ 2 ^ 47) (x : BitVec 64) :
    q.contains (x.toNat / pageBytes) = true ↔ (x - a).toNat < q.count * 4096 := by
  have := x.isLt
  have := a.isLt
  rw [contains_iff, BitVec.toNat_sub]
  unfold pageBytes
  omega

/-- **Zeros in Doppio's memory**, in the pages of `q`. -/
theorem zeros_written {a : BitVec 64} (start : a.toNat = q.first * 4096)
    (top : q.count * 4096 = 0 ∨ a.toNat + q.count * 4096 ≤ 2 ^ 47) (d : DataMem) (x : BitVec 64) :
    (Mem.storeBytes d a (List.replicate (q.count * 4096) 0))[x]? =
      if q.contains (x.toNat / pageBytes) then some 0 else d[x]? := by
  have length : (List.replicate (q.count * 4096) (0 : UInt8)).length = q.count * 4096 :=
    List.length_replicate
  have fits : (List.replicate (q.count * 4096) (0 : UInt8)).length ≤ 2 ^ 64 := by omega
  by_cases inside : q.contains (x.toNat / pageBytes) = true
  · have e : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have got := ConLecheX86.Start.getElem?_storeBytes_in (m := d) (a := a) fits
      (i := (x - a).toNat) (length.symm ▸ (in_range start top x).1 inside)
    rw [e] at got
    rw [ite_eq_left inside]
    exact got.trans (congrArg _ (List.getElem_replicate _))
  · rw [ite_eq_right inside]
    exact ConLecheX86.Start.getElem?_storeBytes_out fits
      (length.symm ▸ fun yes => inside ((in_range start top x).2 yes))
end

end Agree
