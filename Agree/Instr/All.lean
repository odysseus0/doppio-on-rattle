module

public import Agree.Instr.Accept
public import Agree.Decode.Translate
public import Agree.Instr.Products
public import Agree.Instr.Branch
public import Doppio.Headline.Process

/-!
# Every instruction that Doppio's decoder reads

`translate` writes what `Doppio.Bytes.decode` reads in Rattle's syntax. `covers_operation` puts the
instruction files together: Rattle's model of the translation is covered by Kraken's model of the
operation. Two things are asked:

* `accepts`: what can be seen from the bytes and the address of the instruction. The operands are of a
  form that the instruction files treat, and a jump goes to a low address. The kernel checks it for
  every instruction of the binary (`Agree/Instr/Accept.lean`, `Agree/Sweep/Walk.lean`).
* `Fits`: what depends on the state. Only `bsr` with 32 bits and `ret` ask for something.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData RegOrMem Operand Operation AddrExpr ConstExpr ShiftCountExpr
  StatusFlags)
open Doppio (noLabels)
open Doppio.Bytes (Decoded)

/-! ## What the state must satisfy -/

/-- **What an instruction needs of the state**: a 32-bit `bsr` reads a register that is not zero, and
`ret` finds an address below 2^47 on the stack. (`Scans` is also false for a 32-bit `bsr` of memory. That
form is not accepted below, so the binary does not have it.) -/
def Fits {w : Width} (_ : Std.Rco Int64) : Operation w → MachineData → Prop
  | .bsr _ o, k => Scans k o
  | .ret, k => ReturnsLow k
  | _, _ => True

/-- It does not depend on the status flags. -/
theorem Fits.again {w : Width} {p : Std.Rco Int64} {k : MachineData} {op : Operation w}
    {status : StatusFlags} (h : Fits p op k) : Fits p op { k with status } := by
  cases op
  case bsr g o => cases w <;> cases o <;> exact h
  case ret => exact h
  all_goals trivial

theorem low_of_reaches {next distance : Int64} (h : reaches next distance = true) :
    Low (next + distance).toBitVec := Nat.le_of_ble_eq_true h

/-! ## Constants do not depend on the address -/

section
local instance : Labels := noLabels
open Decode (nowhere)

variable {w : Width} {p : Std.Rco Int64}

theorem number_eq {c : ConstExpr} (h : isNumber c = true) : c.interp! nowhere = c.interp! p := by
  cases c <;> first | rfl | cases h

theorem address_eq {e : AddrExpr} (h : plainAddress e = true) : address nowhere e = address p e := by
  have : isNumber e.disp = true := by
    unfold plainAddress at h
    split at h
    · cases h
    · exact h
  unfold address
  rw [number_eq this]

theorem encodable {e : AddrExpr} (h : plainAddress e = true) : Encodable e := by
  intro rip
  unfold plainAddress at h
  split at h
  · cases h
  · rename_i other
    cases i : e.idx with
    | none => rfl
    | some i' => exact (other _ rip i).elim

theorem regMem_eq {o : RegOrMem w} (h : plainRegMem o = true) : regMem nowhere o = regMem p o := by
  cases o with
  | reg => rfl
  | mem e => exact congrArg RegMem.mem (address_eq h)

theorem fine {o : RegOrMem w} (h : plainRegMem o = true) : Fine o := by
  cases o with
  | reg => trivial
  | mem e => exact encodable h

theorem fineSource {o : Operand w} (h : plainOperand o = true) : FineSource o := by
  cases o with
  | regOrMem => exact fine h
  | imm => trivial

theorem constant_eq {c : ConstExpr} (h : isNumber c = true) :
    constant nowhere w c = constant p w c := by
  unfold constant
  rw [number_eq h]

theorem twoOperands_eq {d : RegOrMem w} {o : Operand w} (h : plainRegMem d = true)
    (h' : plainOperand o = true) : twoOperands nowhere d o = twoOperands p d o := by
  cases o with
  | imm v =>
    cases d with
    | reg => simp only [twoOperands, constant_eq (p := p) (c := v) h']
    | mem e => simp only [twoOperands, constant_eq (p := p) (c := v) h', address_eq (p := p) (e := e) h]
  | regOrMem o =>
    cases d with
    | reg =>
      cases o with
      | reg => rfl
      | mem e => simp only [twoOperands, address_eq (p := p) (e := e) h']
    | mem e =>
      cases o with
      | reg => simp only [twoOperands, address_eq (p := p) (e := e) h]
      | mem => rfl

theorem updates_eq {d : RegOrMem w} {o : Operand w} (h : plainRegMem d = true)
    (h' : plainOperand o = true) : updates nowhere d o = updates p d o := by
  unfold updates
  rw [twoOperands_eq h h']

theorem regImm_eq {o : Operand w} (h : plainOperand o = true) : regImm nowhere o = regImm p o := by
  cases o with
  | regOrMem o => cases o <;> rfl
  | imm v => simp only [regImm, constant_eq (p := p) h]

theorem shiftCount_eq {c : ShiftCountExpr} (h : plainCount c = true) :
    shiftCount nowhere c = shiftCount p c := by
  cases c with
  | cl => rfl
  | imm8 v => simp only [shiftCount, number_eq (p := p) h]

theorem pushSource_eq {o : Operand .W64} (h : plainOperand o = true) :
    Decode.pushSource o = pushSource p o := by
  cases o with
  | regOrMem o =>
    cases o with
    | reg => rfl
    | mem e => exact congrArg RegMemImm.mem (address_eq h)
  | imm v => exact congrArg RegMemImm.imm (constant_eq (w := .W64) h)

/-! ## The families together -/

variable {i : Instr}

theorem covers_translated_alu {op : AluOp} {d : RegOrMem w} {o : Operand w}
    (t : Decode.alu op d o = some i) (a : (plainRegMem d && plainOperand o) = true) :
    Covers p (aluOp op d o) i := by
  rw [Bool.and_eq_true] at a
  unfold Decode.alu at t
  rw [updates_eq (p := p) a.1 a.2] at t
  obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 t
  exact covers_alu e (fine a.1) (fineSource a.2)

theorem covers_translated_carry {op : CarryOp} {d : RegOrMem w} {o : Operand w}
    (t : Decode.carry op d o = some i) (a : (plainRegMem d && plainOperand o) = true) :
    Covers p (carryOp op d o) i := by
  rw [Bool.and_eq_true] at a
  unfold Decode.carry at t
  rw [updates_eq (p := p) a.1 a.2] at t
  obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 t
  exact covers_carry e (fine a.1) (fineSource a.2)

theorem covers_translated_unary {op : UnaryOp} {d : RegOrMem w} (t : Decode.unary op d = some i)
    (a : plainRegMem d = true) : Covers p (unaryOp op d) i := by
  unfold Decode.unary at t
  rw [regMem_eq (p := p) a] at t
  cases t
  exact covers_unary (fine a)

theorem covers_translated_shift {op : PlainShift} {g : Kraken.X64.Reg w} {c : ShiftCountExpr}
    (t : Decode.shift op.op (.reg g) c = some i) (a : plainCount c = true) :
    Covers p (shiftOp op (.reg g) c) i := by
  unfold Decode.shift at t
  rw [shiftCount_eq (p := p) a] at t
  cases t
  exact covers_shift

theorem extend_eq {sign : Sign} {v : Width} {g : Kraken.X64.Reg w} {o : RegOrMem v}
    (h : plainRegMem o = true) : extendInstr sign nowhere o g = extendInstr sign p o g := by
  have : narrow nowhere o = narrow p o := by
    cases v <;> first | rfl | simp only [narrow, regMem_eq (p := p) h]
  cases g with
  | low g w => cases w <;> first | rfl | simp only [extendInstr, this]
  | _ => rfl

theorem cmov_eq {cc : Kraken.X64.CondCode} {g : Kraken.X64.Reg w} {o : RegOrMem w}
    (h : plainRegMem o = true) : cmovInstr cc nowhere g o = cmovInstr cc p g o := by
  cases g with
  | low g w => cases w <;> first | rfl | simp only [cmovInstr, regMem_eq (p := p) h]
  | _ => rfl

theorem lea_eq {g : Kraken.X64.Reg w} {e : AddrExpr} (h : plainAddress e = true) :
    leaInstr nowhere e g = leaInstr p e g := by
  cases g with
  | low g w => cases w <;> first | rfl | simp only [leaInstr, address_eq (p := p) h]
  | _ => rfl

theorem bsr_eq {g : Kraken.X64.Reg w} {o : RegOrMem w} (h : plainRegMem o = true) :
    bsrInstr nowhere g o = bsrInstr p g o := by
  cases g with
  | low g w => cases w <;> first | rfl | simp only [bsrInstr, regMem_eq (p := p) h]
  | _ => rfl

theorem imul_eq {d : Option (RegOrMem w)} {l : RegOrMem w} {o : Operand w} (wide : w = .W32 ∨ w = .W64)
    (a : plainRegMem l = true) (a' : plainOperand o = true) : imulInstr p d l o = Decode.imul d l o := by
  rcases wide with rfl | rfl <;> cases o with
  | regOrMem o =>
    cases d with
    | some d => cases d with
      | reg g => cases g; rfl
      | mem => rfl
    | none => cases l with
      | reg g => cases g; simp only [imulInstr, Decode.imul, regMem_eq (p := p) (o := o) a']
      | mem => rfl
  | imm v =>
    cases d with
    | some d => cases d with
      | reg g =>
        cases g
        simp only [imulInstr, Decode.imul, regMem_eq (p := p) a, constant_eq (p := p) (c := v) a']
      | mem => rfl
    | none => cases l with
      | reg g => cases g; rfl
      | mem => rfl

/-- **Kraken's model of an operation covers Rattle's model of its translation**, for every operation
that `Doppio.Bytes.decode` gives in a form that is accepted. -/
theorem covers_operation {op : Operation w} (t : Decode.operation op = some i)
    (a : acceptsOperation p.upper op = true) : CoversWhen (Fits p op) p op i := by
  have two {d : RegOrMem w} {o : Operand w} (a : (plainRegMem d && plainOperand o) = true) :
      plainRegMem d = true ∧ plainOperand o = true := by simpa using a
  cases op
  case mov d o =>
    have ⟨a, a'⟩ := two a
    obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 t
    exact (covers_mov ((twoOperands_eq a a').symm.trans e) (fine a) (fineSource a')).when _
  case add d o => exact (covers_translated_alu (op := .add) t a).when _
  case sub d o => exact (covers_translated_alu (op := .sub) t a).when _
  case and d o => exact (covers_translated_alu (op := .and) t a).when _
  case or d o => exact (covers_translated_alu (op := .or) t a).when _
  case xor d o => exact (covers_translated_alu (op := .xor) t a).when _
  case adc d o => exact (covers_translated_carry (op := .adc) t a).when _
  case sbb d o => exact (covers_translated_carry (op := .sbb) t a).when _
  case inc d => exact (covers_translated_unary (op := .inc) t a).when _
  case dec d => exact (covers_translated_unary (op := .dec) t a).when _
  case neg d => exact (covers_translated_unary (op := .neg) t a).when _
  case not d =>
    cases t
    rw [regMem_eq (p := p) a]
    exact (covers_not (fine a)).when _
  case cmp d o =>
    have ⟨a, a'⟩ := two a
    obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 t
    exact (covers_cmp ((twoOperands_eq a a').symm.trans e) (fine a) (fineSource a')).when _
  case test d o =>
    have ⟨a, a'⟩ := two a
    obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 t
    rw [regMem_eq (p := p) a]
    exact (covers_test ((regImm_eq a').symm.trans e) (fine a)).when _
  case movzx d o =>
    cases d with
    | mem => cases t
    | reg g => exact (covers_extend (sign := .unsigned) ((extend_eq a).symm.trans t) (fine a)).when _
  case movsx d o =>
    cases d with
    | mem => cases t
    | reg g => exact (covers_extend (sign := .signed) ((extend_eq a).symm.trans t) (fine a)).when _
  case cmovcc cc g o => exact (covers_cmov ((cmov_eq a).symm.trans t) (fine a)).when _
  case bsr g o =>
    have a : plainRegMem o = true := by
      cases w <;> cases o <;> first | exact a | cases a
    exact covers_bsr ((bsr_eq a).symm.trans t) (fine a)
  case lea g e => exact (covers_lea ((lea_eq a).symm.trans t) (encodable a)).when _
  case bswap g => exact (covers_bswap t).when _
  case push o =>
    cases w <;> cases t
    rw [pushSource_eq (p := p) a]
    exact (covers_push (fineSource a)).when _
  case pop d =>
    cases w <;> cases t
    cases d with
    | mem => cases a
    | reg g => cases g; exact covers_pop.when _
  case setcc cc d =>
    cases w <;> cases t
    rw [regMem_eq (p := p) a]
    exact (covers_setcc (fine a)).when _
  case mul o =>
    cases w <;> first
      | cases a
      | (cases t; rw [regMem_eq (p := p) a]; exact (covers_mul rfl (fine a)).when _)
  case div o =>
    cases w <;> first
      | cases a
      | (cases t; rw [regMem_eq (p := p) a]; exact (covers_div rfl (fine a)).when _)
  case imul d l o =>
    cases w <;> first
      | cases a
      | exact (covers_imul ((imul_eq (by simp) (two a).1 (two a).2).trans t)
          (fine (two a).1) (fineSource (two a).2)).when _
  case shl d c | shr d c | sar d c =>
    cases d with
    | mem => cases w <;> cases a
    | reg g =>
      cases w <;> first
        | cases a
        | exact (covers_translated_shift (op := .shl) t a).when _
        | exact (covers_translated_shift (op := .shr) t a).when _
        | exact (covers_translated_shift (op := .sar) t a).when _
  case xchg d g =>
    cases d with
    | mem => cases a
    | reg g' => cases t; exact covers_xchg.when _
  case jmp target =>
    cases w <;> cases target <;> try cases t
    rename_i c
    cases c <;> try cases a
    rename_i d
    exact (covers_jmp (c := .int64 d) (low_of_reaches (distance := d) a)).when _
  case call target =>
    cases w <;> cases target <;> try cases t
    rename_i c
    cases c <;> try cases a
    rename_i d
    exact (covers_call (c := .int64 d) (low_of_reaches (distance := d) a)).when _
  case ret => cases w <;> cases t; exact covers_ret
  case prefetch l e =>
    cases l <;> try cases t
    rw [address_eq (p := p) a]
    exact covers_prefetch.when _
  all_goals cases t

end
end Agree
