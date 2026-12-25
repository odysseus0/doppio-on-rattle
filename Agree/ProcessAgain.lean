module

public import Agree.Instructions

/-!
# An instruction that starts again

On some processors an update of memory may fault after it has written its flags. The instruction then
starts again with those flags (`LeftBehind`). Its outcomes are the same, since it does not read them.
A shift by zero is the exception: it keeps the old flags. Doppio's binary shifts no operand in
memory.
-/

@[expose] public section
namespace Agree
open Kraken (Labels)
open Kraken.X64 (Width MachineData StatusFlags Operation)

variable {w : Width}

/-- A shift of memory is not by zero. -/
def Shifts [Labels] (p : Std.Rco Int64) (k : MachineData) : Operation w → Prop
  | .shl (.mem _) c | .shr (.mem _) c | .sar (.mem _) c => c.interpMasked k p w ≠ 0
  | _ => True

theorem outcomes_again [Labels] {p : Std.Rco Int64} {k : MachineData} {status : StatusFlags}
    {op : Operation w} (left : LeftBehind op (flagsOf k.status k.df) (flagsOf status k.df))
    (shifts : Shifts p k op) : outcomes op p { k with status } = outcomes op p k := by
  cases op
  case add d o | sub d o | and d o | or d o | xor d o =>
    cases d with
    | reg _ => exact left.elim
    | mem _ => cases o with
      | imm _ => rfl
      | regOrMem o => cases o <;> rfl
  case neg d =>
    cases d with
    | reg _ => exact left.elim
    | mem _ => rfl
  case inc d | dec d =>
    cases d with
    | reg _ => exact left.elim
    | mem _ =>
      have cf : status.cf = k.status.cf := left.2
      show Kraken.X64.Operation.interp _ _ _ _ _ = _
      simp only [Operation.interp, Kraken.X64.RegOrMem.interp, MachineData.load, cf]
  case shl d c | shr d c | sar d c =>
    cases d with
    | reg _ => exact left.elim
    | mem e =>
      have zero : (c.interpMasked k p w == 0) = false := beq_false_of_ne shifts
      have zero' : (c.interpMasked { k with status } p w == 0) = false := zero
      have load : ∀ (addr : BitVec 64) (ret ret' : w.type → MachineData → Kraken.X64.Effects),
          (∀ v dmem, ret v { k with status, dmem } = ret' v { k with dmem }) →
          MachineData.load { k with status } addr w ret = MachineData.load k addr w ret' := by
        intro addr ret ret' same
        simp only [MachineData.load, same]
      simp only [outcomes, Operation.interp, Kraken.X64.RegOrMem.interp]
      refine load _ _ _ fun v dmem => ?_
      have zero : (c.interpMasked { k with dmem } p w == 0) = false := zero
      have zero' : (c.interpMasked { k with status, dmem } p w == 0) = false := zero
      simp only [zero, zero']
      rfl
  all_goals exact left.elim

theorem LeftBehind.df {op : Operation w} {old f : X86.Flags} (left : LeftBehind op old f) :
    f.df = old.df := by
  cases op
  case inc d | dec d => cases d <;> first | exact left.1 | exact left.elim
  case add d _ | sub d _ | and d _ | or d _ | xor d _ | neg d | shl d _ | shr d _ | sar d _ =>
    cases d <;> first | exact left | exact left.elim
  all_goals exact left.elim

end Agree
