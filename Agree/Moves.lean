module

public import Agree.Arithmetic

/-!
# Extensions, addresses, conditions and byte order
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation CondCode)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop}

section
variable [Labels]

/-! ## LEA -/

def leaInstr (p : Std.Rco Int64) (e : AddrExpr) : {w : Width} → Kraken.X64.Reg w → Option Instr
  | .W16, .low g _ => some (.move (.lea .b16 (gpr g) (address p e)))
  | .W32, .low g _ => some (.move (.lea .b32 (gpr g) (address p e)))
  | .W64, .low g _ => some (.move (.lea .b64 (gpr g) (address p e)))
  | .W8, _ => none

theorem covers_lea {g : Kraken.X64.Reg w} {e : AddrExpr} {i : Instr} (t : leaInstr p e g = some i)
    (ok : Encodable e) : Covers p (.lea g e) i := by
  intro s late W post k r x h _ a
  have a : post ⟨k.setReg g ((e.interp k.regs p).zeroExtend _), p.upper⟩ := a
  unfold leaInstr at t
  split at t <;> cases t
  all_goals
    refine .bind (.done rfl (.bind (.done (effective ok h.rel.gpr h.rip) ?_)))
    rw [show BitVec.zeroExtend 64 (e.interp k.regs p) = e.interp k.regs p from BitVec.setWidth_eq _]
    exact h.writeReg (.low _ _) _ fun r' h' => h'.ends a

/-! ## Extensions -/

/-- Reads of a narrower operand. -/
def narrow (p : Std.Rco Int64) : {v : Width} → RegOrMem v → Option (Σ z : Size32Down, RegMem z.size)
  | .W8, o => some ⟨.b8, regMem p o⟩
  | .W16, o => some ⟨.b16, regMem p o⟩
  | .W32, o => some ⟨.b32, regMem p o⟩
  | .W64, _ => none

def extendInstr (sign : Sign) (p : Std.Rco Int64) {v : Width} (o : RegOrMem v) :
    {w : Width} → Kraken.X64.Reg w → Option Instr
  | .W16, .low g _ => (narrow p o).map fun o => .move (.extend sign .b16 (gpr g) o.1 o.2)
  | .W32, .low g _ => (narrow p o).map fun o => .move (.extend sign .b32 (gpr g) o.1 o.2)
  | .W64, .low g _ => (narrow p o).map fun o => .move (.extend sign .b64 (gpr g) o.1 o.2)
  | .W8, _ => none

def extendOp {v : Width} : Sign → Kraken.X64.Reg w → RegOrMem v → Operation w
  | .unsigned, g, o => .movzx (.reg g) o
  | .signed, g, o => .movsx (.reg g) o

theorem covers_extend {sign : Sign} {v : Width} {g : Kraken.X64.Reg w} {o : RegOrMem v} {i : Instr}
    (t : extendInstr sign p o g = some i) (ok : Fine o) : Covers p (extendOp sign g o) i := by
  intro s late W post k r x h _ a
  have a : Allows W post (o.interp k p fun u k =>
      .done ⟨k.setReg g (sign.extend w.bits u), p.upper⟩) := by cases sign <;> exact a
  unfold extendInstr at t
  split at t
  case h_4 => cases t
  all_goals
    unfold narrow at t
    split at t <;> cases t <;>
    · refine .bind (.done rfl (.bind (h.read ok a fun u y h a => ?_)))
      exact h.writeReg (.low _ _) _ fun r' h' => h'.ends a

/-! ## Conditions -/

def cond : CondCode → Cond
  | .o => .overflow | .no => .noOverflow | .c => .below | .nc => .aboveOrEqual
  | .z => .equal | .nz => .notEqual | .be => .belowOrEqual | .a => .above
  | .s => .negative | .ns => .nonNegative | .p => .parityEven | .np => .parityOdd
  | .l => .less | .ge => .greaterOrEqual | .le => .lessOrEqual | .g => .greater

theorem cond_holds (cc : CondCode) (t : StatusFlags) (df : Bool) :
    (cond cc).holds (flagsOf t df) = cc.interp t := by
  obtain ⟨cf, pf, af, zf, sf, of⟩ := t
  cases cc <;> cases cf <;> cases zf <;> cases sf <;> cases of <;> rfl

theorem Held.cond (h : Held s W p r₀ x₀ k r x) (cc : CondCode) :
    (Agree.cond cc).holds r.flags = cc.interp k.status := by
  rw [show r.flags = _ from h.rel.flags, cond_holds]

def setccOp (cc : CondCode) (d : RegOrMem .W8) : Operation .W8 := .setcc cc d

theorem covers_setcc {cc : CondCode} {d : RegOrMem .W8} (ok : Fine d) :
    Covers p (.setcc cc d) (.bitOps (.setcc (cond cc) (regMem p d))) := by
  intro s late W post k r x h _ a
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  rw [h.cond]
  have a : Allows W post (k.set d (Bits.ofBool 8 (cc.interp k.status)) p fun data =>
    .done ⟨data, p.upper⟩) := by
    rw [ofBool_eq]; exact a
  exact h.write ok a fun k' r' z h _ a => h.ends a

def cmovInstr (cc : CondCode) (p : Std.Rco Int64) :
    {w : Width} → Kraken.X64.Reg w → RegOrMem w → Option Instr
  | .W16, .low g _, o => some (.move (.cmovcc (cond cc) .b16 (.inPlace (gpr g)) (regMem p o)))
  | .W32, .low g _, o => some (.move (.cmovcc (cond cc) .b32 (.inPlace (gpr g)) (regMem p o)))
  | .W64, .low g _, o => some (.move (.cmovcc (cond cc) .b64 (.inPlace (gpr g)) (regMem p o)))
  | .W8, _, _ => none

theorem Allows.known {o : RegOrMem w} {ret : w.type → MachineData → Effects}
    (a : Allows W post (o.interp k p ret)) : ∃ v, Allows W post (ret v k) := by
  cases o with
  | reg g => exact ⟨_, a⟩
  | mem e => have ⟨v, _, a⟩ := Allows.load a; exact ⟨v, a⟩

abbrev widthOf (_ : RegOrMem w) : Width := w

theorem covers_cmov {cc : CondCode} {g : Kraken.X64.Reg w} {o : RegOrMem w} {i : Instr}
    (t : cmovInstr cc p g o = some i) (ok : Fine o) : Covers p (.cmovcc cc g o) i := by
  intro s late W post k r x h _ a
  replace a : Allows W post (o.interp k p fun v k =>
    .done ⟨k.setReg g (if cc.interp k.status then v else k.regs.get g), p.upper⟩) := a
  unfold cmovInstr at t
  split at t <;> cases t
  all_goals
    rename_i g o _
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    rw [h.cond]
    cases c : cc.interp k.status with
    | true =>
      refine .bind (.done rfl (.bind (h.readReg (.low g (widthOf o)) (.bind ?_))))
      refine h.read ok a fun v y h a => ?_
      rw [c] at a
      exact h.writeReg (.low g (widthOf o)) v fun r' h' => h'.ends a
    | false =>
      refine .bind (Runs.shows fun skip => .bind (h.readReg (.low g (widthOf o)) ?_))
      cases skip with
      | true =>
        have ⟨v, a⟩ := a.known
        rw [c] at a
        exact .bind (.done rfl (h.writeReg (.low g (widthOf o)) _ fun r' h' => h'.ends a))
      | false =>
        refine .bind (h.read ok a fun v y h a => ?_)
        rw [c] at a
        exact h.writeReg (.low g (widthOf o)) _ fun r' h' => h'.ends a

/-! ## Byte order -/

def bswapInstr : {w : Width} → Kraken.X64.Reg w → Option Instr
  | .W32, .low g _ => some (.move (.bswap .b32 (gpr g)))
  | .W64, .low g _ => some (.move (.bswap .b64 (gpr g)))
  | _, _ => none

theorem toNat_join {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem reverse32 (x : BitVec 32) : reverseLanes 8 x =
    (x.take 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.drop 24).setWidth 32 := by
  refine BitVec.eq_of_toNat_eq ?_
  have := x.isLt
  simp only [reverseLanes, Bits.ofLanes, Bits.ofList, Bits.lane, Bits.slice, Bits.zext, List.range,
    List.range.loop, List.map, List.foldr, BitVec.drop, BitVec.take, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, toNat_join, Bits.toNat,
    Bits.ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.reducePow]
  omega

theorem reverse64 (x : BitVec 64) : reverseLanes 8 x =
    (x.take 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++ x.extractLsb' 32 8 ++
      x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++ x.drop 56).setWidth 64 := by
  refine BitVec.eq_of_toNat_eq ?_
  have := x.isLt
  simp only [reverseLanes, Bits.ofLanes, Bits.ofList, Bits.lane, Bits.slice, Bits.zext, List.range,
    List.range.loop, List.map, List.foldr, BitVec.drop, BitVec.take, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, toNat_join, Bits.toNat,
    Bits.ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.reducePow, Nat.div_one]
  generalize x.toNat / 72057594037927936 % 256 = b7
  generalize x.toNat / 281474976710656 % 256 = b6
  generalize x.toNat / 1099511627776 % 256 = b5
  generalize x.toNat / 4294967296 % 256 = b4
  generalize x.toNat / 16777216 % 256 = b3
  generalize x.toNat / 65536 % 256 = b2
  generalize x.toNat / 256 % 256 = b1
  generalize x.toNat % 256 = b0
  omega

theorem covers_bswap {g : Kraken.X64.Reg w} {i : Instr} (t : bswapInstr g = some i) :
    Covers p (.bswap g) i := by
  intro s late W post k r x h _ a
  unfold bswapInstr at t
  split at t <;> cases t
  · rename_i g _
    refine .bind (.done rfl (.bind (h.readReg (.low g .W32) ?_)))
    refine h.writeReg (.low g .W32) _ fun r' h' => h'.ends ?_
    exact Eq.mp (congrArg (fun v => post ⟨k.setReg (.low g .W32) v, p.upper⟩) (reverse32 _).symm) a
  · rename_i g _
    refine .bind (.done rfl (.bind (h.readReg (.low g .W64) ?_)))
    refine h.writeReg (.low g .W64) _ fun r' h' => h'.ends ?_
    exact Eq.mp (congrArg (fun v => post ⟨k.setReg (.low g .W64) v, p.upper⟩) (reverse64 _).symm) a

/-! ## Exchange -/

theorem covers_xchg {g g' : Kraken.X64.Reg w} :
    Covers p (.xchg (.reg g) g') (.exchange (.xchg (size w) (.reg (reg g)) (reg g'))) := by
  intro s late W post k r x h _ a
  refine .bind (.done rfl (.bind (h.readReg g' (.bind (.bind (h.readReg g (.bind ?_)))))))
  refine h.writeReg g _ fun r' h' => .done rfl ?_
  exact h'.writeReg g' _ fun r' h' => h'.ends a

end
end Agree
