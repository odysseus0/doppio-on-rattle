module

public import Doppio.Bytes.Decode
public import Agree.Scan
public import X86.Decode.Encodable

/-!
# Kraken's instruction as Rattle's instruction

`Doppio.Bytes.decode` reads bytes as an instruction in Kraken's syntax. `translate` writes that
instruction in Rattle's syntax. It uses the translations that the other files prove correct; the
products, the stack instructions and the jumps have a translation of their own here.
-/

@[expose] public section
namespace Agree.Decode
open X86 X86.Insn
open Kraken.X64 (Width RegOrMem Operand Operation AddrExpr CondCode)
open Doppio.Bytes (Decoded)

/-- A decoded instruction names no label. -/
@[reducible] def noLabels : Kraken.Labels := ⟨fun _ => none⟩

/-- The constants of a decoded instruction are numbers, so its address does not matter. -/
@[reducible] def nowhere : Std.Rco Int64 := ⟨0, 0⟩

section
local instance : Kraken.Labels := noLabels

def sizeUp : Width → Option Size16Up
  | .W8 => none | .W16 => some .b16 | .W32 => some .b32 | .W64 => some .b64

def pushSource : Operand .W64 → RegMemImm .b64
  | .regOrMem (.reg g) => .reg (reg g)
  | .regOrMem (.mem e) => .mem (address nowhere e)
  | .imm v => .imm (constant nowhere .W64 v)

def imul : {w : Width} → Option (RegOrMem w) → RegOrMem w → Operand w → Option Instr
  | .W16, none, .reg (.low g _), .regOrMem o =>
    some (.arithmetic (.imul .b16 (.inPlace (gpr g)) (regMem nowhere o) .set))
  | .W32, none, .reg (.low g _), .regOrMem o =>
    some (.arithmetic (.imul .b32 (.inPlace (gpr g)) (regMem nowhere o) .set))
  | .W64, none, .reg (.low g _), .regOrMem o =>
    some (.arithmetic (.imul .b64 (.inPlace (gpr g)) (regMem nowhere o) .set))
  | .W16, some (.reg (.low g _)), o, .imm v =>
    some (.arithmetic (.imulImm .b16 (gpr g) (regMem nowhere o) (constant nowhere .W16 v) .set))
  | .W32, some (.reg (.low g _)), o, .imm v =>
    some (.arithmetic (.imulImm .b32 (gpr g) (regMem nowhere o) (constant nowhere .W32 v) .set))
  | .W64, some (.reg (.low g _)), o, .imm v =>
    some (.arithmetic (.imulImm .b64 (gpr g) (regMem nowhere o) (constant nowhere .W64 v) .set))
  | _, _, _, _ => none

def alu {w : Width} (op : AluOp) (d : RegOrMem w) (o : Operand w) : Option Instr :=
  (updates nowhere d o).map fun t => .arithmetic (.alu op (size w) (.inPlace t) .set)

def carry {w : Width} (op : CarryOp) (d : RegOrMem w) (o : Operand w) : Option Instr :=
  (updates nowhere d o).map fun t => .arithmetic (.withCarry op (size w) (.inPlace t))

def unary {w : Width} (op : UnaryOp) (d : RegOrMem w) : Option Instr :=
  some (.arithmetic (.unary op (size w) (.inPlace ((regMem nowhere d).rmwDest .unlocked)) .set))

def shift {w : Width} (op : ShiftOp) (d : RegOrMem w) (c : Kraken.X64.ShiftCountExpr) :
    Option Instr :=
  some (.shift (.shift op (size w) (.inPlace (regMem nowhere d)) (shiftCount nowhere c) .set))

def distance (c : Kraken.X64.ConstExpr) : Bits 64 := (c.interp! nowhere).toBitVec

/-- Rattle's syntax for an operation of Kraken's syntax that `Doppio.Bytes.decode` gives. -/
def operation : {w : Width} → Operation w → Option Instr
  | w, .mov d o => (twoOperands nowhere d o).map fun t => .move (.mov (size w) t)
  | _, .movzx (.reg g) o => extendInstr .unsigned nowhere o g
  | _, .movsx (.reg g) o => extendInstr .signed nowhere o g
  | .W64, .push o => some (.stack (.push .b64 (pushSource o)))
  | .W64, .pop d => some (.stack (.pop .b64 (regMem nowhere d)))
  | .W8, .setcc cc d => some (.bitOps (.setcc (cond cc) (regMem nowhere d)))
  | _, .cmovcc cc g o => cmovInstr cc nowhere g o
  | _, .lea g e => leaInstr nowhere e g
  | _, .add d o => alu .add d o
  | _, .sub d o => alu .sub d o
  | _, .and d o => alu .and d o
  | _, .or d o => alu .or d o
  | _, .xor d o => alu .xor d o
  | _, .adc d o => carry .adc d o
  | _, .sbb d o => carry .sbb d o
  | w, .cmp d o => (twoOperands nowhere d o).map fun t => .arithmetic (.cmp (size w) t)
  | w, .test d o => (regImm nowhere o).map fun i =>
      .arithmetic (.test (size w) (regMem nowhere d) i)
  | _, .inc d => unary .inc d
  | _, .dec d => unary .dec d
  | _, .neg d => unary .neg d
  | w, .not d =>
    some (.arithmetic (.not (size w) (.inPlace ((regMem nowhere d).rmwDest .unlocked))))
  | w, .mul o => some (.arithmetic (.mul .unsigned (size w) (regMem nowhere o) .set))
  | w, .div o => some (.arithmetic (.div .unsigned (size w) (regMem nowhere o) .set))
  | _, .imul d a b => imul d a b
  | _, .shl d c => shift .shl d c
  | _, .shr d c => shift .shr d c
  | _, .sar d c => shift .sar d c
  | _, .bswap g => bswapInstr g
  | _, .bsr g o => bsrInstr nowhere g o
  | w, .xchg d g => some (.exchange (.xchg (size w) (regMem nowhere d) (reg g)))
  | .W64, .jmp (.rel c) => some (.branch (.jmp .b64 (distance c)))
  | .W64, .call (.rel c) => some (.branch (.call .b64 (distance c)))
  | .W64, .ret => some (.branch (.ret .b64 0#16))
  | _, .prefetch .t0 e => some (.cache (.prefetch .t0 (address nowhere e)))
  | _, _ => none

/-- **Rattle's syntax for what `Doppio.Bytes.decode` reads.** -/
def translate : Decoded → Option Instr
  | .instr (.regular .W64 _ op) => operation op
  | .instr _ => none
  | .jcc cc d => some (.branch (.jcc (cond cc) .b64 d.toBitVec))
  | .syscall => some (.far .syscall)

end
end Agree.Decode
