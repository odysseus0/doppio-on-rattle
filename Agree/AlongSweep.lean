module

public import Bsrl.Sound
public import Agree.DecodeSweep

/-!
# The calls of the binary

A sweep over a section, instruction after instruction. It looks at each `call`: it is longer than one byte, and the
address after it is one at which control may arrive (`Bsrl.arriveN`). It looks at each `bsr` with 32 bits: it is one of
four. Lean's kernel evaluates the sweep.
-/

@[expose] public section
namespace Agree.Along
open Kraken.X64
open Doppio Doppio.Bytes
open Agree.Decode (Boundary)
open Bsrl (force force_eq arriveN)

/-- What is asked of an instruction of `n` bytes that ends at the address `a`. A `bsr` with 32 bits is one of the four
that `Bsrl/Main.lean` speaks of (`Bsrl.sites`). -/
def callOk (d : Decoded) (n a : Nat) : Bool :=
  match d with
  | .instr (.regular _ _ (.call _)) => Nat.ble 2 n && arriveN a
  | .instr (.regular _ .W32 (.bsr _ _)) =>
    force (Nat.sub a n) fun b =>
      Nat.beq b 0x2001fa40 || (Nat.beq b 0x2001faba || (Nat.beq b 0x2001fbc8 || Nat.beq b 0x2001fc3a))
  | _ => true

/-- From the offset `o` of a section at the address `addr`: `N` holds the bytes from `o` on. -/
def callSweep (addr stop : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, N, o =>
    bif Nat.beq o stop then true else
    force (Nat.mod N 1329227995784915872903807060280344576) fun M =>
    match decode (leBytes 15 M) with
    | none => false
    | some (d, n) =>
      force n fun n =>
      force (Nat.add o n) fun o' =>
      Nat.ble o' stop && (callOk d n (Nat.add addr o') &&
        force (Nat.shiftRight N (Nat.mul 8 n)) fun N' => callSweep addr stop fuel N' o')

/-- The sweep of the offsets from `o` to `stop`. -/
def callPart (s : Section) (o stop : Nat) : Bool :=
  Nat.ble (s.offset + stop + 15) s.file.size &&
  callSweep s.addr stop (Nat.sub stop o + 1) (s.window o (Nat.sub (Nat.add stop 15) o)) o

/-- The decoder comes from one offset to the other, and each instruction on the way is as asked. -/
inductive Steps (s : Section) : Nat → Nat → Prop
  | here (o : Nat) : Steps s o o
  | next {o n e : Nat} {d : Decoded} : decode (s.bytes o 15) = some (d, n) → callOk d n (s.addr + (o + n)) = true →
      Steps s (o + n) e → Steps s o e

theorem Steps.trans {s : Section} {a b c : Nat} (h : Steps s a b) (h' : Steps s b c) : Steps s a c := by
  induction h with
  | here => exact h'
  | next dec ok _ ih => exact .next dec ok (ih h')

/-- A way through the whole section meets each instruction of it. -/
theorem Steps.all {s : Section} (h : Steps s 0 s.size) {o : Nat} (b : Boundary s o) (lt : o < s.size) :
    ∃ d n, decode (s.bytes o 15) = some (d, n) ∧ callOk d n (s.addr + (o + n)) = true := by
  have way : ∀ {o}, Boundary s o → Steps s o s.size ∨ s.size ≤ o := by
    intro o b
    induction b with
    | front => exact .inl h
    | next _ lt e ih =>
      rcases ih with ih | ih
      · cases ih with
        | here => exact absurd lt (Nat.lt_irrefl _)
        | next e' _ rest =>
          rw [e] at e'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e')
          exact .inl rest
      · omega
  rcases way b with way | way
  · cases way with
    | here => exact absurd lt (Nat.lt_irrefl _)
    | next e ok _ => exact ⟨_, _, e, ok⟩
  · omega

theorem callSweep_sound {s : Section} (hw : s.file.WF) {o stop : Nat} (h : s.offset + stop + 15 ≤ s.file.size) :
    ∀ (fuel x : Nat), o ≤ x → x ≤ stop →
      callSweep s.addr stop fuel (s.window o (stop + 15 - o) >>> (8 * (x - o))) x = true → Steps s x stop
  | 0, _, _, _, hs => by simp [callSweep] at hs
  | fuel + 1, x, hox, hxs, hs => by
    simp only [callSweep, force_eq] at hs
    cases e : Nat.beq x stop with
    | true => exact Nat.eq_of_beq_eq_true e ▸ .here _
    | false =>
      rw [e, Bool.cond_false] at hs
      have hwb := Bsrl.window_bytes hw h hox hxs
      rw [show (2 : Nat) ^ 120 = 1329227995784915872903807060280344576 by decide] at hwb
      rw [show Nat.mod (s.window o (stop + 15 - o) >>> (8 * (x - o))) 1329227995784915872903807060280344576 =
        (s.window o (stop + 15 - o) >>> (8 * (x - o))) % 1329227995784915872903807060280344576 from rfl, hwb] at hs
      cases hdec : decode (s.bytes x 15) with
      | none => rw [hdec] at hs; simp at hs
      | some r =>
        obtain ⟨d, n⟩ := r
        rw [hdec] at hs
        simp only [Bool.and_eq_true] at hs
        obtain ⟨hle, ok, hrest⟩ := hs
        have hle : x + n ≤ stop := Nat.le_of_ble_eq_true hle
        refine .next hdec ok (callSweep_sound hw (o := o) h fuel (x + n) (by omega) hle ?_)
        rw [show 8 * (x + n - o) = 8 * (x - o) + 8 * n by omega, Nat.shiftRight_add]
        exact hrest

theorem callPart_sound {s : Section} (hw : s.file.WF) {o stop : Nat} (le : o ≤ stop) (h : callPart s o stop = true) :
    Steps s o stop := by
  simp only [callPart, Bool.and_eq_true] at h
  refine callSweep_sound hw (o := o) (Nat.le_of_ble_eq_true h.1) (stop.sub o + 1) o (Nat.le_refl _) le ?_
  rw [Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero]
  exact h.2

end Agree.Along
