module

public import Agree.DecodeTranslate
public import Agree.Products
public import Agree.Branch
public import Doppio.Headline.Process

/-!
# Every instruction that Doppio's decoder reads

`translate` writes what `Doppio.Bytes.decode` reads in Rattle's syntax. `covers_operation` puts the
instruction files together: Rattle's model of the translation is covered by Kraken's model of the
operation. Two things are asked:

* `accepts`: what can be seen from the bytes and the address of the instruction. The operands are of a
  form that the instruction files treat, and a jump goes to a low address. The kernel checks it for
  every instruction of the binary (`Agree/AcceptBinary`).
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

/-! ## What the bytes and the address must satisfy -/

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

/-! ## `ret` -/

/-- A value in memory is unique. -/
theorem Value.unique {w : Width} {d : DataMem} {a : BitVec 64} {u v : BitVec w.bits}
    (h : Value d a w u) (h' : Value d a w v) : u = v := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  have small : i / 8 < w.bytes := by cases w <;> simp only [Width.bits, Width.bytes] at lt ⊢ <;> omega
  obtain ⟨b, e, l⟩ := h (i / 8) small
  obtain ⟨b', e', l'⟩ := h' (i / 8) small
  rw [e] at e'
  cases e'
  have same := congrArg (·.getLsbD (i % 8)) (l.symm.trans l')
  simp only [getLsbD_lane _ _ _ (Nat.mod_lt i (by decide))] at same
  rwa [show 8 * (i / 8) + i % 8 = i by omega] at same

/-- **The condition on `ret` follows from where a run goes**: if every outcome that Kraken's model leaves
open is at a low address, the return address is low. -/
theorem returnsLow_of_outcomes [Labels] {w : Width} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
    {k : MachineData} {post : Kraken.MachineState MachineData → Prop}
    (a : Allows W post (outcomes (w := w) .ret p k)) (low : ∀ m, post m → Low m.pc.toBitVec) :
    ReturnsLow k := by
  replace a : Allows W post (k.load (k.regs.get64 .rsp) .W64 fun v k =>
    .done ⟨{ k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp + 8#64) }, .ofBitVec v⟩) := a
  have ⟨v, here, a⟩ := Allows.load a
  intro v' here'
  rw [here'.unique here]
  exact low _ a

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

theorem covers_translated_imul {d : Option (RegOrMem w)} {l : RegOrMem w} {o : Operand w}
    (t : Decode.imul d l o = some i) (wide : w = .W32 ∨ w = .W64)
    (a : (plainRegMem l && plainOperand o) = true) : Covers p (.imul d l o) i := by
  rw [Bool.and_eq_true] at a
  refine covers_imul (.trans ?_ t) (fine a.1) (fineSource a.2)
  rcases wide with rfl | rfl <;> cases o with
  | regOrMem o =>
    cases d with
    | some d => cases d with
      | reg g => cases g; rfl
      | mem => rfl
    | none => cases l with
      | reg g => cases g; simp only [imulInstr, Decode.imul, regMem_eq (p := p) (o := o) a.2]
      | mem => rfl
  | imm v =>
    cases d with
    | some d => cases d with
      | reg g =>
        cases g
        simp only [imulInstr, Decode.imul, regMem_eq (p := p) a.1, constant_eq (p := p) (c := v) a.2]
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
      | exact (covers_translated_imul t (by simp) a).when _
  case shl d c =>
    cases d with
    | mem => cases w <;> cases a
    | reg g => cases w <;> first | cases a | exact (covers_translated_shift (op := .shl) t a).when _
  case shr d c =>
    cases d with
    | mem => cases w <;> cases a
    | reg g => cases w <;> first | cases a | exact (covers_translated_shift (op := .shr) t a).when _
  case sar d c =>
    cases d with
    | mem => cases w <;> cases a
    | reg g => cases w <;> first | cases a | exact (covers_translated_shift (op := .sar) t a).when _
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
