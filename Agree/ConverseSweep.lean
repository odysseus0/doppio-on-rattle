module

public import Agree.AcceptBinary
public import Agree.Shifts

/-!
# The binary shifts registers of 32 and 64 bits only

`accepts` also lets shifts of 8 and 16 bits through. There Intel's processors leave one more flag undefined than AMD's,
so the converse leaves them out (`Agree/ConverseShifts`). The kernel finds here that the binary has none.
-/

@[expose] public section
namespace Agree
open Doppio.Bytes (Decoded)
open Kraken.X64 (Operation Width)

/-- If the operation is a shift, it shifts 32 or 64 bits. -/
def wideOperation : {w : Width} → Operation w → Bool
  | .W32, .shl .. | .W32, .shr .. | .W32, .sar .. | .W64, .shl .. | .W64, .shr .. | .W64, .sar .. => true
  | _, .shl .. | _, .shr .. | _, .sar .. => false
  | _, _ => true

def wideShift : Decoded → Bool
  | .instr (.regular _ _ op) => wideOperation op
  | _ => true

namespace Decode
open X86 Doppio.Bytes Doppio.Bytes.Binary

/-- From the offset `o` to the offset `e`, each instruction that is a shift shifts 32 or 64 bits. -/
inductive Wide (s : Section) : Nat → Nat → Prop
  | nil {o : Nat} : Wide s o o
  | cons {o n e : Nat} {d : Decoded} : Doppio.Bytes.decode (s.bytes o 15) = some (d, n) →
      wideShift d = true → Wide s (o + n) e → Wide s o e

theorem Wide.append {s : Section} {o m e : Nat} (h : Wide s o m) (h' : Wide s m e) : Wide s o e := by
  induction h with
  | nil => exact h'
  | cons d a _ ih => exact .cons d a (ih h')

theorem Wide.all {s : Section} (h : Wide s 0 s.size) {o : Nat} (b : Boundary s o) (lt : o < s.size) :
    ∃ d n, Doppio.Bytes.decode (s.bytes o 15) = some (d, n) ∧ wideShift d = true := by
  have : ∀ {o}, Boundary s o → Wide s o s.size ∨ s.size ≤ o := by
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

/-- The number `N` holds the bytes from the offset `o` on. Reads `count` instructions and gives the offset after them,
if each shift is wide. (As `acceptSweep`.) -/
def wideSweep : (count : Nat) → (N o : Nat) → Option Nat
  | 0, _, o => some o
  | count + 1, N, o =>
    compute (Nat.mod N (2 ^ 120)) fun M =>
    match Doppio.Bytes.decode (leBytes 15 M) with
    | none => none
    | some (d, n) =>
      match wideShift d with
      | false => none
      | true => compute (Nat.add o n) fun o' =>
        compute (Nat.shiftRight N (Nat.mul 8 n)) fun N' => wideSweep count N' o'

theorem wideSweep_le : ∀ {count N o e : Nat}, wideSweep count N o = some e → o ≤ e
  | 0, _, _, _, h => by cases h; exact Nat.le_refl _
  | count + 1, N, o, e, h => by
    unfold wideSweep at h
    simp only [compute_eq] at h
    split at h
    · cases h
    split at h
    · cases h
    exact Nat.le_trans (Nat.le_add_right _ _) (wideSweep_le h)

theorem Wide.of_sweep {s : Section} : ∀ {count N o e m : Nat}, Holds s o m N → e + 15 ≤ o + m →
    wideSweep count N o = some e → Wide s o e
  | 0, _, _, _, _, _, _, h => by cases h; exact .nil
  | count + 1, N, o, e, m, hold, room, h => by
    have front := wideSweep_le h
    unfold wideSweep at h
    simp only [compute_eq] at h
    split at h
    · cases h
    rename_i d n dec
    split at h
    · cases h
    rename_i ok
    have back : o + n ≤ e := wideSweep_le h
    have read : leBytes 15 (Nat.mod N (2 ^ 120)) = s.bytes o 15 := by
      have := hold.low (n := 15) (by omega) 0 15 (Nat.le_refl _)
      rw [Nat.zero_mul, Nat.add_zero] at this
      exact this
    rw [read] at dec
    exact .cons dec ok (Wide.of_sweep (hold.shift (by omega)) (by omega) h)

/-- One stretch of a section: `count` instructions from the offset `o` to the offset `e`. -/
def wideStretch (s : Section) (count o e : Nat) : Bool :=
  match Nat.ble (s.offset + e + 15) s.file.size with
  | false => false
  | true => match wideSweep count (s.window o (Nat.sub (Nat.add e 15) o)) o with
    | none => false
    | some e' => Nat.beq e' e

theorem Wide.of_stretch {s : Section} (wf : s.file.WF) (count : Nat) {o e : Nat}
    (h : wideStretch s count o e = true) : Wide s o e := by
  unfold wideStretch at h
  split at h
  · cases h
  rename_i room
  have room := Nat.le_of_ble_eq_true room
  split at h
  · cases h
  rename_i e' found
  obtain rfl := Nat.eq_of_beq_eq_true h
  have front := wideSweep_le found
  refine Wide.of_sweep (m := e' + 15 - o) (fun j lt => ?_) (by omega) found
  exact s.window_byte (n := e' + 15 - o) wf lt (by omega)

theorem startText_wide : Wide startText 0 startText.size := .of_stretch binary_wf 210 (by decide +kernel)

theorem wide0 : Wide text 0 8022 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide1 : Wide text 8022 15321 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide2 : Wide text 15321 24512 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide3 : Wide text 24512 31556 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide4 : Wide text 31556 38747 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide5 : Wide text 38747 46023 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide6 : Wide text 46023 53024 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide7 : Wide text 53024 59990 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide8 : Wide text 59990 67709 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide9 : Wide text 67709 75795 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide10 : Wide text 75795 84214 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide11 : Wide text 84214 92062 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide12 : Wide text 92062 99805 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide13 : Wide text 99805 107118 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide14 : Wide text 107118 114430 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide15 : Wide text 114430 123382 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide16 : Wide text 123382 130892 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide17 : Wide text 130892 139235 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide18 : Wide text 139235 149352 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide19 : Wide text 149352 158865 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide20 : Wide text 158865 166370 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide21 : Wide text 166370 174345 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide22 : Wide text 174345 181866 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide23 : Wide text 181866 190113 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide24 : Wide text 190113 197770 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide25 : Wide text 197770 206030 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide26 : Wide text 206030 216406 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide27 : Wide text 216406 226189 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide28 : Wide text 226189 235100 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide29 : Wide text 235100 243398 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide30 : Wide text 243398 250839 := .of_stretch binary_wf 2000 (by decide +kernel)
theorem wide31 : Wide text 250839 252718 := .of_stretch binary_wf 416 (by decide +kernel)

/-- The checker: 62416 instructions. -/
theorem text_wide : Wide text 0 text.size :=
  (((((wide0.append wide1).append (wide2.append wide3)).append ((wide4.append wide5).append (wide6.append
    wide7))).append (((wide8.append wide9).append (wide10.append wide11)).append ((wide12.append wide13).append
    (wide14.append wide15)))).append ((((wide16.append wide17).append (wide18.append wide19)).append
    ((wide20.append wide21).append (wide22.append wide23))).append (((wide24.append wide25).append
    (wide26.append wide27)).append ((wide28.append wide29).append (wide30.append wide31)))))

end Decode
end Agree
