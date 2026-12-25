module

public import Agree.All
public import Agree.DecodeSweep

/-!
# The check of a section

`Accepted s o e` says that from the offset `o` to the offset `e` of a section of code, Doppio's decoder
reads instruction after instruction, and `accepts` holds of each at its address. The kernel finds this
by evaluation, as in `Agree/DecodeSweep`.
-/

@[expose] public section
namespace Agree.Decode
open X86 Doppio.Bytes

/-- The instructions from the offset `o` to the offset `e` are accepted. -/
inductive Accepted (s : Section) : Nat → Nat → Prop
  | nil {o : Nat} : Accepted s o o
  | cons {o n e : Nat} {d : Decoded} : Doppio.Bytes.decode (s.bytes o 15) = some (d, n) →
      accepts (s.at (o + n)) d = true → Accepted s (o + n) e → Accepted s o e

theorem Accepted.append {s : Section} {o m e : Nat} (h : Accepted s o m) (h' : Accepted s m e) :
    Accepted s o e := by
  induction h with
  | nil => exact h'
  | cons d a _ ih => exact .cons d a (ih h')

/-- If the whole section is accepted, every instruction of it is. -/
theorem Accepted.all {s : Section} (h : Accepted s 0 s.size) {o : Nat} (b : Boundary s o)
    (lt : o < s.size) : ∃ d n, Doppio.Bytes.decode (s.bytes o 15) = some (d, n) ∧
      accepts (s.at (o + n)) d = true := by
  have : ∀ {o}, Boundary s o → Accepted s o s.size ∨ s.size ≤ o := by
    intro o b
    induction b with
    | front => exact .inl h
    | next _ lt e ih =>
      obtain rest | le := ih
      · cases rest with
        | nil => exact absurd lt (Nat.lt_irrefl _)
        | cons e' _ rest =>
          rw [e] at e'
          cases e'
          exact .inl rest
      · omega
  obtain rest | le := this b
  · cases rest with
    | nil => exact absurd lt (Nat.lt_irrefl _)
    | cons d a _ => exact ⟨_, _, d, a⟩
  · omega

/-- The number `N` holds the bytes from the offset `o` on, in a section at the address `base`. Reads
`count` instructions and gives the offset after them, if each is accepted. -/
def acceptSweep (base : Nat) : (count : Nat) → (N o : Nat) → Option Nat
  | 0, _, o => some o
  | count + 1, N, o =>
    compute (Nat.mod N (2 ^ 120)) fun M =>
    match Doppio.Bytes.decode (leBytes 15 M) with
    | none => none
    | some (d, n) =>
      compute (Nat.add o n) fun o' =>
      match accepts (Int64.ofNat (Nat.add base o')) d with
      | false => none
      | true => compute (Nat.shiftRight N (Nat.mul 8 n)) fun N' => acceptSweep base count N' o'

theorem acceptSweep_le {base : Nat} : ∀ {count N o e : Nat}, acceptSweep base count N o = some e →
    o ≤ e
  | 0, _, _, _, h => by cases h; exact Nat.le_refl _
  | count + 1, N, o, e, h => by
    unfold acceptSweep at h
    simp only [compute_eq] at h
    split at h
    · cases h
    split at h
    · cases h
    exact Nat.le_trans (Nat.le_add_right _ _) (acceptSweep_le h)

theorem Accepted.of_sweep {s : Section} : ∀ {count N o e m : Nat}, Holds s o m N → e + 15 ≤ o + m →
    acceptSweep s.addr count N o = some e → Accepted s o e
  | 0, _, _, _, _, _, _, h => by cases h; exact .nil
  | count + 1, N, o, e, m, hold, room, h => by
    have front := acceptSweep_le h
    unfold acceptSweep at h
    simp only [compute_eq] at h
    split at h
    · cases h
    rename_i d n dec
    split at h
    · cases h
    rename_i ok
    have back : o + n ≤ e := acceptSweep_le h
    have read : leBytes 15 (Nat.mod N (2 ^ 120)) = s.bytes o 15 := by
      have := hold.low (n := 15) (by omega) 0 15 (Nat.le_refl _)
      rw [Nat.zero_mul, Nat.add_zero] at this
      exact this
    rw [read] at dec
    exact .cons dec ok (Accepted.of_sweep (hold.shift (by omega)) (by omega) h)

/-- One stretch of a section: `count` instructions from the offset `o` to the offset `e`. -/
def acceptStretch (s : Section) (count o e : Nat) : Bool :=
  match Nat.ble (s.offset + e + 15) s.file.size with
  | false => false
  | true => match acceptSweep s.addr count (s.window o (Nat.sub (Nat.add e 15) o)) o with
    | none => false
    | some e' => Nat.beq e' e

theorem Accepted.of_stretch {s : Section} (wf : s.file.WF) (count : Nat) {o e : Nat}
    (h : acceptStretch s count o e = true) : Accepted s o e := by
  unfold acceptStretch at h
  split at h
  · cases h
  rename_i room
  have room := Nat.le_of_ble_eq_true room
  split at h
  · cases h
  rename_i e' found
  obtain rfl := Nat.eq_of_beq_eq_true h
  have front := acceptSweep_le found
  refine Accepted.of_sweep (m := e' + 15 - o) (fun j lt => ?_) (by omega) found
  exact s.window_byte (n := e' + 15 - o) wf lt (by omega)

end Agree.Decode
