module

public import Doppio.Headline.Process
public import Doppio.Bytes.Fast

/-!
# What the sweep asks of the control flow

Each of the four `bsrl` of the binary ends a guard of six instructions, and the first two, `andl` and `je`, leave the
guard if the source is zero. So the source is not zero if control comes to the `bsrl` only through its guard. `leads`
says this of one instruction: outside the guards, it sends the process to no instruction of a guard but the first.
The sweep (`Agree/Sweep/Walk.lean`) checks it for every instruction of the binary.
-/

open Kraken.X64 Doppio Doppio.Bytes

@[expose] public section
namespace Bsrl

/-- The addresses of the instructions of a guard, `andl`, `je`, `testb`, `je`, `bswapl`, `bsrl`, and of the next one.
-/
structure Window where
  and : Nat
  je1 : Nat
  test : Nat
  je2 : Nat
  bswap : Nat
  bsr : Nat
  after : Nat

/-- The four guards. -/
def windows : List Window := [
  ⟨0x2001fa2a, 0x2001fa30, 0x2001fa36, 0x2001fa38, 0x2001fa3e, 0x2001fa40, 0x2001fa43⟩,
  ⟨0x2001faa4, 0x2001faaa, 0x2001fab0, 0x2001fab2, 0x2001fab8, 0x2001faba, 0x2001fabd⟩,
  ⟨0x2001fbb2, 0x2001fbb8, 0x2001fbbe, 0x2001fbc0, 0x2001fbc6, 0x2001fbc8, 0x2001fbcb⟩,
  ⟨0x2001fc2c, 0x2001fc32, 0x2001fc34, 0x2001fc36, 0x2001fc38, 0x2001fc3a, 0x2001fc3d⟩]

/-- The instructions of a guard behind its `andl`. -/
def Window.inner (w : Window) : List Nat := [w.je1, w.test, w.je2, w.bswap, w.bsr]

/-- **The addresses at which control may arrive** from outside the guards: all but the inner ones. The first two tests
only save time. -/
def arriveN (a : Nat) : Bool :=
  Nat.blt a 0x2001fa30 || (Nat.blt 0x2001fc3a a || !windows.any fun w => w.inner.any (Nat.beq a))

def Arrive (pc : Int64) : Prop := arriveN pc.toBitVec.toNat = true

/-- The operations of the decoder's table after which the process goes on at the next instruction. -/
def plain {w : Width} : Operation w → Bool
  | .mov .. | .movzx .. | .movsx .. | .push .. | .pop .. | .setcc .. | .cmovcc .. | .lea .. | .add .. | .adc ..
  | .sub .. | .sbb .. | .cmp .. | .test .. | .and .. | .or .. | .xor .. | .inc .. | .dec .. | .neg .. | .not ..
  | .mul .. | .div .. | .imul .. | .shl .. | .shr .. | .sar .. | .bswap .. | .bsr .. | .xchg .. | .prefetch .. => true
  | _ => false

def plus (a : Nat) (d : Int64) : Nat := Nat.mod (Nat.add a d.toBitVec.toNat) 18446744073709551616

/-- Every place where the instruction `d` can send the process, other than by `ret`, is in `arriveN`; so is the
address after a `call`. `a` is the address after the instruction. -/
def okAt (d : Decoded) (a : Nat) : Bool :=
  match d with
  | .syscall => arriveN a
  | .jcc _ c => arriveN a && arriveN (plus a c)
  | .instr (.regular _ _ (.jmp (.rel (.int64 c)))) => arriveN (plus a c)
  | .instr (.regular _ _ (.call (.rel (.int64 c)))) => arriveN a && arriveN (plus a c)
  | .instr (.regular _ _ .ret) => true
  | .instr (.regular _ _ op) => plain op && arriveN a
  | .instr (.avx ..) => false

/-- **What the sweep asks of the control flow** at an instruction `d` of `n` bytes that ends at the address `a`. It is
in a guard, or it sends the process only where control may arrive. A `bsr` with 32 bits is one of the four, and a
`call` is longer than one byte (`Agree/Along/Twin.lean` needs that). -/
def leads (d : Decoded) (n a : Nat) : Bool :=
  match d with
  | .instr (.regular _ _ (.call _)) => Nat.ble 2 n && okAt d a
  | .instr (.regular _ .W32 (.bsr _ _)) => windows.any fun w => Nat.beq (a - n) w.bsr
  | _ => okAt d a || windows.any fun w => Nat.beq (a - n) w.and || w.inner.any (Nat.beq (a - n))

/-- Control may not arrive inside a guard. -/
theorem inner_closed : ∀ w ∈ windows, ∀ a ∈ w.inner, arriveN a = false := by decide +kernel

/-- An instruction at which control may arrive leads out of the guards, or it is the `andl` of one. -/
theorem leads_out {d : Decoded} {n a : Nat} (ok : leads d n a = true) (h : arriveN (a - n) = true) :
    okAt d a = true ∨ ∃ w ∈ windows, a - n = w.and := by
  have closed {w : Window} (hw : w ∈ windows) (inner : a - n ∈ w.inner) : False :=
    Bool.noConfusion (h.symm.trans (inner_closed w hw _ inner))
  unfold leads at ok
  split at ok
  · exact .inl (Bool.and_eq_true_iff.mp ok).2
  · obtain ⟨w, hw, e⟩ := List.any_eq_true.mp ok
    exact (closed hw (Nat.eq_of_beq_eq_true e ▸ by simp [Window.inner])).elim
  · rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · exact .inl ok
    · obtain ⟨w, hw, e⟩ := List.any_eq_true.mp ok
      rcases Bool.or_eq_true_iff.mp e with e | e
      · exact .inr ⟨w, hw, Nat.eq_of_beq_eq_true e⟩
      · obtain ⟨x, hx, e⟩ := List.any_eq_true.mp e
        exact (closed hw (Nat.eq_of_beq_eq_true e ▸ hx)).elim

/- The check refuses a jump into a guard, a step into one from the instruction before it, and a `bsrl` elsewhere. -/
example : leads (.jcc .z 0x30) 2 0x2001fa00 = false := by decide +kernel
example : leads .syscall 2 0x2001fa30 = false := by decide +kernel
example : leads (.instr (.regular .W64 .W32 (.bsr (.low .rcx .W32) (.reg (.low .rdx .W32))))) 3 0x2001fa00 = false := by
  decide +kernel

end Bsrl
