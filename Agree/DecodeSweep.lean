module

public import Agree.DecodeCheck
public import Agree.DecodePrefix

/-!
# A section of code, instruction after instruction

`Boundary s o` says that Doppio's decoder, started at the front of the section `s`, begins an
instruction at the offset `o`. `sweep` finds these offsets by evaluation and looks the bytes of every
instruction up in a table of strings that are known to be read alike by both decoders.
-/

@[expose] public section
namespace Agree.Decode
open X86 Doppio.Bytes

/-! ## What is proved of a section -/

/-- Reading the section from its front with `Doppio.Bytes.decode`, an instruction begins at `o`. -/
inductive Boundary (s : Section) : Nat → Prop
  | front : Boundary s 0
  | next {o n : Nat} {d : Decoded} : Boundary s o → o < s.size →
      Doppio.Bytes.decode (s.bytes o 15) = some (d, n) → Boundary s (o + n)

/-- **The decoders agree at the offset `o`.** Doppio's decoder reads an instruction of `n` bytes, and
from exactly these bytes Rattle's decoder reads the translation of it, on every processor that has
CMOV, with APX switched on or off. -/
def AgreeAt (s : Section) (o : Nat) : Prop :=
  ∃ d n i, Doppio.Bytes.decode (s.bytes o 15) = some (d, n) ∧ translate d = some i ∧
    ∀ (cpu : CpuModel) (apx : Bool), cpu.has .cmov = true →
      decodeBytes ⟨cpu, .long64, apx, false⟩ ((s.bytes o n).map (BitVec.ofNat 8)) = some i

/-- `k` instructions that the decoders read alike lie between two offsets. -/
inductive Run (s : Section) : Nat → Nat → Nat → Prop
  | nil {o : Nat} : Run s 0 o o
  | cons {k o n e : Nat} {d : Decoded} : AgreeAt s o →
      Doppio.Bytes.decode (s.bytes o 15) = some (d, n) → Run s k (o + n) e → Run s (k + 1) o e

theorem Run.append {s : Section} {k l o m e : Nat} (h : Run s k o m) (h' : Run s l m e) :
    Run s (k + l) o e := by
  induction h with
  | nil => rw [Nat.zero_add]; exact h'
  | cons a d _ ih => rw [Nat.succ_add]; exact .cons a d (ih h')

theorem Run.le {s : Section} {k o e : Nat} (h : Run s k o e) : o ≤ e := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ ih => omega

/-- A run through the whole section meets every instruction of it. -/
theorem Run.all {s : Section} {k : Nat} (h : Run s k 0 s.size) {o : Nat} (b : Boundary s o)
    (lt : o < s.size) : AgreeAt s o := by
  have : ∀ {o}, Boundary s o → ∃ k, Run s k o s.size ∨ s.size ≤ o := by
    intro o b
    induction b with
    | front => exact ⟨k, .inl h⟩
    | next _ lt e ih =>
      obtain ⟨k, run | le⟩ := ih
      · cases run with
        | nil => exact absurd lt (Nat.lt_irrefl _)
        | cons _ e' run =>
          rw [e] at e'
          cases e'
          exact ⟨_, .inl run⟩
      · omega
  obtain ⟨k, run | le⟩ := this b
  · cases run with
    | nil => exact absurd lt (Nat.lt_irrefl _)
    | cons a => exact a
  · omega

/-! ## A table of strings -/

/-- Strings as numbers (`unkey`), in order. -/
inductive Tree
  | leaf (keys : List Nat)
  | node (least : Nat) (below above : Tree)

def Tree.All (P : Nat → Prop) : Tree → Prop
  | .leaf l => ∀ k ∈ l, P k
  | .node _ a b => a.All P ∧ b.All P

def among (k : Nat) : List Nat → Bool
  | [] => false
  | x :: l => match Nat.beq k x with
    | true => true
    | false => among k l

def Tree.has (k : Nat) : Tree → Bool
  | .leaf l => among k l
  | .node m a b => match Nat.ble m k with
    | true => b.has k
    | false => a.has k

theorem among_mem {k : Nat} : ∀ {l : List Nat}, among k l = true → k ∈ l
  | x :: l, h => by
    unfold among at h
    split at h
    · rename_i e; rw [Nat.eq_of_beq_eq_true e]; exact .head _
    · exact .tail _ (among_mem h)

theorem Tree.All.get {P : Nat → Prop} {k : Nat} : ∀ {t : Tree}, t.All P → t.has k = true → P k
  | .leaf _, h, e => h k (among_mem e)
  | .node _ _ _, h, e => by
    unfold Tree.has at e
    split at e
    · exact h.2.get e
    · exact h.1.get e

/-! ## The sweep -/

/-- `k n`, with `n` computed first (as `Doppio.Bytes.force`). -/
def compute {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem compute_eq {α : Type} (n : Nat) (k : Nat → α) : compute n k = k n := by cases n <;> rfl

/-- The number `N` holds the bytes from the offset `o` on. Reads `count` instructions and gives the
offset after them, if the table has the bytes of each. -/
def sweep (t : Tree) : (count : Nat) → (N o : Nat) → Option Nat
  | 0, _, o => some o
  | count + 1, N, o =>
    compute (Nat.mod N (2 ^ 120)) fun M =>
    match Doppio.Bytes.decode (leBytes 15 M) with
    | none => none
    | some (_, n) =>
      compute n fun n =>
      compute (Nat.add (Nat.mod N (Nat.pow 2 (Nat.mul 8 n))) (Nat.mul n (2 ^ 120))) fun k =>
      match t.has k with
      | false => none
      | true =>
        compute (Nat.shiftRight N (Nat.mul 8 n)) fun N' => compute (Nat.add o n) fun o' =>
          sweep t count N' o'

/-- The bytes of the number `N`, `m` of them, are the bytes of the section from the offset `o` on. -/
def Holds (s : Section) (o m N : Nat) : Prop := ∀ j, j < m → N / 256 ^ j % 256 = s.byte (o + j)

theorem pow256 (n : Nat) : 2 ^ (8 * n) = 256 ^ n := by rw [Nat.pow_mul]

theorem Holds.low {s : Section} {o m N n : Nat} (h : Holds s o m N) (le : n ≤ m) (r : Nat) (c : Nat)
    (c' : n ≤ c) : leBytes n (N % 256 ^ c + r * 256 ^ c) = s.bytes o n := by
  refine leBytes_eq_bytes fun j lt => ?_
  rw [← h j (by omega), show c = j + (c - j) by omega, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm r, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.mod_mul_right_div_self, show c - j = (c - j - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc,
    Nat.add_mul_mod_self_right, Nat.mod_mul_left_mod]

theorem Holds.shift {s : Section} {o m N n : Nat} (h : Holds s o m N) (le : n ≤ m) :
    Holds s (o + n) (m - n) (N >>> (8 * n)) := by
  intro j lt
  rw [Nat.shiftRight_eq_div_pow, pow256, Nat.div_div_eq_div_mul, ← Nat.pow_add, h (n + j) (by omega),
    Nat.add_assoc]

theorem bytes_append (s : Section) (o m n : Nat) :
    s.bytes o (m + n) = s.bytes o m ++ s.bytes (o + m) n := by
  unfold Section.bytes Doppio.File.bytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  show _ = s.file.byte _
  rw [Function.comp_apply]; congr 1; omega

theorem bytes_length (s : Section) (o n : Nat) : (s.bytes o n).length = n := by
  unfold Section.bytes Doppio.File.bytes
  rw [List.length_map, List.length_range]

theorem sweep_le {t : Tree} : ∀ {count N o e : Nat}, sweep t count N o = some e → o ≤ e
  | 0, _, _, _, h => by cases h; exact Nat.le_refl _
  | count + 1, N, o, e, h => by
    unfold sweep at h
    simp only [compute_eq] at h
    split at h
    · cases h
    split at h
    · cases h
    exact Nat.le_trans (Nat.le_add_right _ _) (sweep_le h)

theorem unkey_eq {s : Section} {o m N n : Nat} (h : Holds s o m N) (le : n ≤ m) (le' : n ≤ 15) :
    unkey (N % 2 ^ (8 * n) + n * 2 ^ 120) = s.bytes o n := by
  have whole : (2 : Nat) ^ 120 = 256 ^ (15 - n) * 256 ^ n := by
    rw [← Nat.pow_add, show 15 - n + n = 15 by omega]
  have small : N % 2 ^ (8 * n) < 2 ^ 120 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold unkey
  rw [show (N % 2 ^ (8 * n) + n * 2 ^ 120) / 2 ^ 120 = n by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.zero_add],
    pow256, whole, ← Nat.mul_assoc]
  exact h.low le _ _ (Nat.le_refl _)

/-- **What the sweep finds.** -/
theorem Run.of_sweep {s : Section} {t : Tree} (ok : t.All fun k => Agrees (unkey k)) :
    ∀ {count N o e m : Nat}, Holds s o m N → e + 15 ≤ o + m → sweep t count N o = some e →
      Run s count o e
  | 0, _, o, _, _, _, _, h => by cases h; exact .nil
  | count + 1, N, o, e, m, hold, room, h => by
    have front := sweep_le h
    unfold sweep at h
    simp only [compute_eq] at h
    split at h
    · cases h
    rename_i d n dec
    split at h
    · cases h
    rename_i has
    have back : o + n ≤ e := sweep_le h
    have read : leBytes 15 (Nat.mod N (2 ^ 120)) = s.bytes o 15 := by
      have := hold.low (n := 15) (by omega) 0 15 (Nat.le_refl _)
      rw [Nat.zero_mul, Nat.add_zero] at this
      exact this
    rw [read] at dec
    have size := (Doppio.Bytes.decode_pos dec).2
    rw [bytes_length] at size
    have agree := ok.get has
    rw [show Nat.add (Nat.mod N (Nat.pow 2 (Nat.mul 8 n))) (Nat.mul n (2 ^ 120)) =
      N % 2 ^ (8 * n) + n * 2 ^ 120 from rfl, unkey_eq hold (by omega) size] at agree
    obtain ⟨d', i, dec', same, all⟩ := agree
    have dec'' := decode_append dec' (s.bytes (o + n) (15 - n))
    rw [← bytes_append, show n + (15 - n) = 15 by omega, dec, bytes_length] at dec''
    cases dec''
    exact .cons ⟨d, n, i, dec, same, all⟩ dec (Run.of_sweep ok (hold.shift (by omega)) (by omega) h)

/-- One stretch of a section: `count` instructions from the offset `o` to the offset `e`. -/
def stretch (t : Tree) (s : Section) (count o e : Nat) : Bool :=
  match Nat.ble (s.offset + e + 15) s.file.size with
  | false => false
  | true => match sweep t count (s.window o (Nat.sub (Nat.add e 15) o)) o with
    | none => false
    | some e' => Nat.beq e' e

theorem Run.of_stretch {s : Section} {t : Tree} (wf : s.file.WF)
    (ok : t.All fun k => Agrees (unkey k)) {count o e : Nat} (h : stretch t s count o e = true) :
    Run s count o e := by
  unfold stretch at h
  split at h
  · cases h
  rename_i room
  have room := Nat.le_of_ble_eq_true room
  split at h
  · cases h
  rename_i e' found
  obtain rfl := Nat.eq_of_beq_eq_true h
  have front := sweep_le found
  refine Run.of_sweep ok (m := e' + 15 - o) (fun j lt => ?_) (by omega) found
  exact s.window_byte (n := e' + 15 - o) wf lt (by omega)

end Agree.Decode
