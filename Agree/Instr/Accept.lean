module

public import Doppio.Headline.Process

/-!
# The forms of the instructions that the comparison treats

`accepts` can be seen from the bytes and the address of an instruction. Its operands are of a form that the
instruction files treat, and a jump goes to a low address. The sweep (`Agree/Sweep/Walk.lean`) checks it for every
instruction of the binary, and `covers_operation` (`Agree/Instr/All.lean`) needs it.
-/

@[expose] public section
namespace Agree
open Kraken.X64 (Width RegOrMem Operand Operation AddrExpr ConstExpr ShiftCountExpr)
open Doppio.Bytes (Decoded)

/-- The constant is a number. -/
def isNumber : ConstExpr → Bool
  | .int64 _ => true
  | _ => false

/-- The displacement is a number, and an address relative to RIP has no index. -/
def plainAddress (e : AddrExpr) : Bool :=
  match e.base, e.idx with
  | some .rip, some _ => false
  | _, _ => isNumber e.disp

def plainRegMem {w : Width} : RegOrMem w → Bool
  | .reg _ => true
  | .mem e => plainAddress e

def plainOperand {w : Width} : Operand w → Bool
  | .regOrMem o => plainRegMem o
  | .imm v => isNumber v

def plainCount : ShiftCountExpr → Bool
  | .cl => true
  | .imm8 v => isNumber v

/-- User code may jump over `distance` bytes from `next`. -/
def reaches (next distance : Int64) : Bool :=
  Nat.ble ((next + distance).toBitVec.toNat + 1) (2 ^ 47)

/-- An operation that ends at the address `next` is of a form that the instruction files treat. -/
def acceptsOperation (next : Int64) : {w : Width} → Operation w → Bool
  | _, .mov d o | _, .add d o | _, .sub d o | _, .and d o | _, .or d o | _, .xor d o | _, .adc d o
  | _, .sbb d o | _, .cmp d o | _, .test d o => plainRegMem d && plainOperand o
  | _, .movzx _ o | _, .movsx _ o | _, .cmovcc _ _ o => plainRegMem o
  | .W32, .bsr _ (.mem _) => false
  | _, .bsr _ o => plainRegMem o
  | _, .push o => plainOperand o
  | _, .pop (.reg (.low _ .W64)) => true
  | _, .setcc _ d | _, .inc d | _, .dec d | _, .neg d | _, .not d => plainRegMem d
  | _, .lea _ e | _, .prefetch .t0 e => plainAddress e
  | .W32, .mul o | .W64, .mul o | .W32, .div o | .W64, .div o => plainRegMem o
  | .W32, .imul _ l o | .W64, .imul _ l o => plainRegMem l && plainOperand o
  | .W32, .shl (.reg _) c | .W32, .shr (.reg _) c | .W32, .sar (.reg _) c
  | .W64, .shl (.reg _) c | .W64, .shr (.reg _) c | .W64, .sar (.reg _) c => plainCount c
  | _, .bswap _ | _, .xchg (.reg _) _ | _, .ret => true
  | _, .jmp (.rel (.int64 d)) | _, .call (.rel (.int64 d)) => reaches next d
  | _, _ => false

/-- What the kernel checks for an instruction of the binary that ends at the address `next`. -/
def accepts (next : Int64) : Decoded → Bool
  | .syscall => true
  | .jcc _ d => reaches next d
  | .instr (.regular .W64 _ op) => acceptsOperation next op
  | .instr _ => false

end Agree
