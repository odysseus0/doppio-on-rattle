module

public import Agree.Along.Live
public import Doppio.Bytes.PlaceChain

/-!
# The same program with some of its bytes moved up by one

Doppio's theorem about the text is about every layout of Kraken: any sizes of the instructions. This file makes from
one layout of a program a second one in which chosen offsets are moved up by one byte and every other offset is where
it was. The blocks of bytes between two parts take up the difference, and so does the size of the instruction before.
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open ConLecheX86.Check
open Doppio.Bytes (isFill isCodeDir gapDir)

/-- An offset after the move: `S` says which offsets move. -/
def up (S : Nat → Bool) (n : Nat) : Nat := n + (S n).toNat

theorem up_mono (S : Nat → Bool) {a b : Nat} (h : a ≤ b) : up S a ≤ up S b := by
  unfold up
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · have := Bool.toNat_le (S a); omega

theorem up_of {S : Nat → Bool} {n : Nat} (h : S n = false) : up S n = n := by simp [up, h]

/-- An address after the move, for a program that begins at `a`. -/
def moved (S : Nat → Bool) (a x : Int64) : Int64 := if S (x - a).toBitVec.toNat then x + 1 else x

theorem moved_at (S : Nat → Bool) (a : Int64) {n : Nat} (h : n < 2 ^ 64) :
    moved S a (a + Int64.ofNat n) = a + Int64.ofNat (up S n) := by
  have e : (a + Int64.ofNat n - a).toBitVec.toNat = n := by
    rw [Int64.add_comm, Int64.add_sub_cancel, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  unfold moved up
  rw [e]
  cases S n with
  | false => rfl
  | true =>
    show a + Int64.ofNat n + 1 = a + Int64.ofNat (n + 1)
    rw [Int64.ofNat_add, Int64.add_assoc]
    rfl

/-- A block of bytes at its new size: the same block if the size is the same. -/
def fill (n : Nat) : Directive → Directive
  | .byteArray arr => if n = arr.size then .byteArray arr else gapDir n
  | d => d

theorem fill_instr {n : Nat} {d : Directive} {i : Instr} : fill n d = .instr i ↔ d = .instr i := by
  cases d <;> simp [fill, gapDir]
  split <;> simp

theorem fill_label {n : Nat} {d : Directive} {l : Kraken.Label} : fill n d = .label l ↔ d = .label l := by
  cases d <;> simp [fill, gapDir]
  split <;> simp

theorem fill_isFill (n : Nat) (d : Directive) : isFill (fill n d) = isFill d := by
  cases d <;> simp [fill, gapDir]
  split <;> rfl

theorem labels_fill (F : Nat → Nat) : ∀ (l : Program) (j : Nat),
    Kraken.Program.labels (l.mapIdx fun i d => fill (F (j + i)) d) = Kraken.Program.labels l
  | [], _ => rfl
  | d :: l, j => by
    have ih := labels_fill F l (j + 1)
    rw [List.mapIdx_cons]
    simp only [Kraken.Program.labels, List.filterMap_cons] at ih ⊢
    have e : (fun i d => fill (F (j + (i + 1))) d) = fun i d => fill (F (j + 1 + i)) d := by
      funext i d; rw [show j + (i + 1) = j + 1 + i by omega]
    rw [e, ih]
    cases d with
    | byteArray arr =>
      have : fill (F (j + 0)) (.byteArray arr) = .byteArray arr ∨
          ∃ n, fill (F (j + 0)) (.byteArray arr) = gapDir n := by
        unfold fill; dsimp only; split
        · exact .inl rfl
        · exact .inr ⟨_, rfl⟩
      rcases this with e | ⟨n, e⟩ <;> rw [e] <;> rfl
    | _ => rfl

/-- Behind the end of a program nothing is added. -/
theorem before_min (p : Program) [Layout p] (k : Nat) :
    p.toExecutable.sizeBefore k = p.toExecutable.sizeBefore (min k p.length) := by
  by_cases h : k ≤ p.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    unfold Kraken.Executable.sizeBefore
    rw [List.take_of_length_le (by simp only [Layout.apply, List.length_mapIdx]; omega),
      List.take_of_length_le (by simp only [Layout.apply, List.length_mapIdx]; omega)]

section
variable (S : Nat → Bool) (X rest : Program) [W : WellFormedLayout (X ++ rest)]

/-- The size of the directive `k` after the move. -/
def newSize (k : Nat) : Nat :=
  up S ((X ++ rest).toExecutable.sizeBefore (k + 1)) - up S ((X ++ rest).toExecutable.sizeBefore k)

/-- The program after the first part `X`, with the blocks of bytes at their new sizes. -/
def newRest : Program := rest.mapIdx fun i d => fill (newSize S X rest (X.length + i)) d

/-- **What makes the move possible.** -/
structure Movable : Prop where
  noFill : ∀ (k : Nat) (d : Directive), (X ++ rest)[k]? = some d → isFill d = false
  first : ∀ d ∈ X, isCodeDir d = true
  word : ∀ (k n : Nat) (e : ConstExpr), (X ++ rest)[k]? = some (.word n e) →
    S ((X ++ rest).toExecutable.sizeBefore k) = S ((X ++ rest).toExecutable.sizeBefore (k + 1))
  instr : ∀ (k : Nat) (i : Instr), (X ++ rest)[k]? = some (.instr i) →
    S ((X ++ rest).toExecutable.sizeBefore k) = true →
      S ((X ++ rest).toExecutable.sizeBefore (k + 1)) = true ∨ 2 ≤ W.size k
  last : S ((X ++ rest).toExecutable.sizeBefore (X ++ rest).length) = false

/-- The layout after the move. -/
@[instance_reducible] def newLayout : Layout (X ++ newRest S X rest) where
  start := W.start + Int64.ofNat (S 0).toNat
  instrSize k := max 1 (newSize S X rest k)
  instrSize_pos _ := by omega
  alignSize _ := 0

variable {S X rest} (M : Movable S X rest)
include M

theorem Movable.get (k : Nat) :
    (X ++ newRest S X rest)[k]? = ((X ++ rest)[k]?).map (fill (newSize S X rest k)) := by
  by_cases h : k < X.length
  · rw [List.getElem?_append_left h, List.getElem?_append_left h, List.getElem?_eq_getElem h]
    have c := M.first _ (List.getElem_mem h)
    revert c
    cases X[k] <;> first | (intro; rfl) | exact fun c => nomatch c
  · obtain ⟨j, rfl⟩ : ∃ j, k = X.length + j := ⟨k - X.length, by omega⟩
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      newRest, List.getElem?_mapIdx]

theorem Movable.instr_iff {k : Nat} {i : Instr} :
    (X ++ newRest S X rest)[k]? = some (.instr i) ↔ (X ++ rest)[k]? = some (.instr i) := by
  rw [M.get]
  cases (X ++ rest)[k]? <;> simp [fill_instr]

theorem Movable.label_iff {k : Nat} {l : Kraken.Label} :
    (X ++ newRest S X rest)[k]? = some (.label l) ↔ (X ++ rest)[k]? = some (.label l) := by
  rw [M.get]
  cases (X ++ rest)[k]? <;> simp [fill_label]

omit M in
theorem new_length : (X ++ newRest S X rest).length = (X ++ rest).length := by simp [newRest]

theorem Movable.size {k : Nat} (hk : k < (X ++ rest).length) :
    letI := newLayout S X rest
    Layout.size (p := X ++ newRest S X rest) k = newSize S X rest k := by
  letI := newLayout S X rest
  have hd := List.getElem?_eq_getElem hk
  have step := before_succ hd
  have get := M.get k
  rw [hd] at get
  unfold Layout.size
  rw [get]
  have grow := up_mono S (show (X ++ rest).toExecutable.sizeBefore k ≤ (X ++ rest).toExecutable.sizeBefore (k + 1) by
    omega)
  revert hd
  generalize (X ++ rest)[k] = d
  intro hd
  cases d with
  | instr i =>
    show max 1 (newSize S X rest k) = _
    have pos := size_instr hd
    have : 1 ≤ newSize S X rest k := by
      unfold newSize up at *
      cases a : S ((X ++ rest).toExecutable.sizeBefore k) with
      | false => simp only [Bool.toNat_false]; omega
      | true =>
        rcases M.instr k i hd a with b | b
        · rw [b]; omega
        · simp only [Bool.toNat_true]; omega
    omega
  | label l =>
    rw [size_label hd] at step
    show 0 = _
    unfold newSize
    rw [show (X ++ rest).toExecutable.sizeBefore (k + 1) = (X ++ rest).toExecutable.sizeBefore k from step]
    omega
  | byteArray arr =>
    dsimp only [Option.map_some, fill]
    by_cases h : newSize S X rest k = arr.size
    · rw [ite_eq_left h]; exact h.symm
    · rw [ite_eq_right h]
      show (Array.replicate _ (0 : UInt8)).size = _
      exact Array.size_replicate
  | word n e =>
    show n = _
    have : W.size k = n := by unfold Layout.size; rw [hd]
    unfold newSize up
    rw [← M.word k n e hd]
    omega
  | align _ _ => exact nomatch M.noFill k _ hd
  | nop _ => exact nomatch M.noFill k _ hd
  | nops _ => exact nomatch M.noFill k _ hd

/-- **The offset of each directive is the old one, moved.** -/
theorem Movable.before (k : Nat) (hk : k ≤ (X ++ rest).length) :
    letI := newLayout S X rest
    (S 0).toNat + (X ++ newRest S X rest).toExecutable.sizeBefore k =
      up S ((X ++ rest).toExecutable.sizeBefore k) := by
  letI := newLayout S X rest
  induction k with
  | zero =>
    rw [Doppio.Bytes.sizeBefore_zero, Doppio.Bytes.sizeBefore_zero]
    unfold up
    omega
  | succ k ih =>
    have ih := ih (by omega)
    have hd : (X ++ newRest S X rest)[k]? = some _ := List.getElem?_eq_getElem (by rw [new_length]; omega)
    have hc : (X ++ newRest S X rest).toExecutable.program[k]? =
        some { directive := (X ++ newRest S X rest)[k]'(by rw [new_length]; omega),
               size := Layout.size (p := X ++ newRest S X rest) k } := by
      rw [Layout.apply_getElem?, hd]; rfl
    have grow := up_mono S ((X ++ rest).toExecutable.sizeBefore_mono (show k ≤ k + 1 by omega))
    rw [Kraken.Executable.sizeBefore_succ _ hc, ← Nat.add_assoc, ih]
    dsimp only
    rw [M.size (by omega)]
    unfold newSize
    omega

/-- **The layout after the move is one of Kraken's.** -/
@[instance_reducible] def Movable.layout : WellFormedLayout (X ++ newRest S X rest) :=
  { newLayout S X rest with
    no_overflow := by
      letI := newLayout S X rest
      have h := M.before _ (Nat.le_refl _)
      have old := W.no_overflow
      rw [Doppio.Bytes.size_eq_sizeBefore] at old ⊢
      rw [up_of M.last] at h
      rw [new_length]
      omega
    unique_labels := by
      have u := W.unique_labels
      have e := labels_fill (newSize S X rest) rest X.length
      simp only [Kraken.Program.labels, List.filterMap_append] at u e ⊢
      rw [newRest, e]
      exact u }

omit M in
theorem before_lt (k : Nat) (hk : k ≤ (X ++ rest).length) : (X ++ rest).toExecutable.sizeBefore k < 2 ^ 64 := by
  have h := (X ++ rest).toExecutable.sizeBefore_mono hk
  have o := W.no_overflow
  rw [Doppio.Bytes.size_eq_sizeBefore] at o
  omega

/-- **Each directive is at its old address, moved.** -/
theorem Movable.addr {k : Nat} (hk : k ≤ (X ++ rest).length) :
    letI := M.layout
    (X ++ newRest S X rest).toExecutable.addrOf k = moved S W.start ((X ++ rest).toExecutable.addrOf k) := by
  letI := M.layout
  have h := M.before k hk
  show W.start + Int64.ofNat (S 0).toNat + Int64.ofNat _ = moved S W.start (W.start + Int64.ofNat _)
  rw [moved_at _ _ (before_lt k hk), Int64.add_assoc, ← Int64.ofNat_add]
  exact congrArg (fun n => W.start + Int64.ofNat n) h

theorem Movable.before_all (k : Nat) :
    letI := newLayout S X rest
    (S 0).toNat + (X ++ newRest S X rest).toExecutable.sizeBefore k =
      up S ((X ++ rest).toExecutable.sizeBefore k) := by
  letI := newLayout S X rest
  rw [before_min (X ++ rest) k, before_min (X ++ newRest S X rest) k, new_length]
  exact M.before _ (Nat.min_le_right _ _)

theorem Movable.addr_all (k : Nat) :
    letI := M.layout
    (X ++ newRest S X rest).toExecutable.addrOf k = moved S W.start ((X ++ rest).toExecutable.addrOf k) := by
  letI := M.layout
  have h := M.before_all k
  have lt : (X ++ rest).toExecutable.sizeBefore k < 2 ^ 64 := by
    rw [before_min]; exact before_lt _ (Nat.min_le_right _ _)
  show W.start + Int64.ofNat (S 0).toNat + Int64.ofNat _ = moved S W.start (W.start + Int64.ofNat _)
  rw [moved_at _ _ lt, Int64.add_assoc, ← Int64.ofNat_add]
  exact congrArg (fun n => W.start + Int64.ofNat n) h

/-- **Each label is at its old address, moved.** -/
theorem Movable.label {l : Kraken.Label} (h : (((X ++ rest).toExecutable.labels).label? l).isSome) :
    letI := M.layout
    @label! (X ++ newRest S X rest).toExecutable.labels l =
      moved S W.start (@label! (X ++ rest).toExecutable.labels l) := by
  letI := M.layout
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  have mem : l ∈ Kraken.Program.labels (X ++ rest) := Kraken.label?_eq_some_mem ha
  obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp mem
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hd
  cases d <;> first | cases hdl | skip
  have := (List.getElem?_eq_some_iff.mp hk).1
  rw [label_at! hk, label_at! (M.label_iff.mpr hk)]
  exact M.addr (by omega)

end

end Agree.Along
