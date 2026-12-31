module

public import Agree.Model.Memory

/-!
# Operands

Kraken's addresses in Rattle's syntax (`address`), and rules for reading, writing and updating operands. The lemmas
`covers_…` are made of these rules, so that they need not look at how either model computes an address.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand AddressSize Reg64)

instance : AddressSize := ⟨.W64⟩

variable {W : BitVec 64 → Prop} {post : Kraken.MachineState MachineData → Prop}
  {k : MachineData} {w : Width} {s : WpEnv} {late : Flags → Prop} {x : InstrState} {r : Regs}
  {p : Std.Rco Int64}

/-! ## Addresses -/

def scale : Width → Insn.Scale
  | .W8 => .x1 | .W16 => .x2 | .W32 => .x4 | .W64 => .x8

/-- The segment that an address uses unless a prefix names another. -/
def segment (e : AddrExpr) : Seg :=
  match e.base with
  | some (.reg .rsp) | some (.reg .rbp) => .ss
  | _ => .ds

def origin (e : AddrExpr) : Insn.AddrOrigin :=
  match e.base with
  | some .rip => .rip
  | some (.reg b) => .regs (some (gpr b)) (e.idx.map fun i => ⟨gpr i.reg, scale i.scale⟩)
  | none => .regs none (e.idx.map fun i => ⟨gpr i.reg, scale i.scale⟩)

section
variable [Labels]

/-- An address with 64 bits. -/
def address (p : Std.Rco Int64) (e : AddrExpr) : Insn.Address :=
  ⟨segment e, origin e, (e.disp.interp! p).toBitVec, .b64⟩

/-- An address relative to RIP has no index. -/
def Encodable (e : AddrExpr) : Prop := e.base = some .rip → e.idx = none

theorem shift_scale (b : BitVec 64) (c : Width) :
    b <<< (scale c).shift = b * BitVec.ofNat 64 c.bytes := by
  refine BitVec.eq_of_toNat_eq ?_
  cases c <;> simp [scale, Insn.Scale.shift, Width.bytes, Nat.shiftLeft_eq]

theorem addressSize (b : BitVec 64) : b.toAddressSize.signed = b.toInt := by
  show (BitVec.extractLsb' 0 64 b).toInt = _
  rw [BitVec.extractLsb'_eq_self]

theorem address_value {e : AddrExpr} (ok : Encodable e)
    (gprs : ∀ g, r.gpr.get (gpr g) = k.regs.get64 g) (rip : r.rip = p.upper.toBitVec) :
    Insn.AddrOrigin.value r (origin e) + (e.disp.interp! p).toBitVec =
      (e.interp k.regs p).zeroExtend 64 := by
  have index (i : Kraken.X64.AddrIndex) : r.gpr.get (gpr i.reg) <<< (scale i.scale).shift =
      BitVec.ofInt 64 ((k.regs.get64 i.reg).toInt * (i.scale.bytes : Int)) := by
    rw [shift_scale, BitVec.ofInt_mul, BitVec.ofInt_toInt, gprs]
    rfl
  have whole (z : BitVec 64) : z.zeroExtend 64 = z := BitVec.setWidth_eq z
  obtain ⟨base, idx, disp⟩ := e
  unfold AddrExpr.interp
  refine .trans ?_ (whole _).symm
  show _ = BitVec.ofInt 64 _
  have number (i : Int64) : BitVec.ofInt 64 i.toInt = i.toBitVec := BitVec.ofInt_toInt
  rw [BitVec.ofInt_add, BitVec.ofInt_add, number]
  congr 1
  cases base with
  | none =>
    cases idx with
    | none => rfl
    | some i =>
      have := index i
      simp only [Insn.AddrOrigin.value, origin, addressSize, Option.map_some, Option.getD_some,
        Option.map_none, Option.getD_none, this]
      rfl
  | some b =>
    cases b with
    | rip =>
      obtain rfl : idx = none := ok rfl
      show r.rip = _ + 0#64
      rw [rip, number, BitVec.add_zero]
    | reg b =>
      have here : r.gpr.get (gpr b) = BitVec.ofInt 64 (k.regs.get64 b).toInt := by
        rw [BitVec.ofInt_toInt, gprs]
      cases idx with
      | none =>
        show r.gpr.get (gpr b) + 0#64 = BitVec.ofInt 64 (BitVec.toAddressSize _).signed + 0#64
        rw [addressSize, here]
      | some i =>
        have := index i
        simp only [Insn.AddrOrigin.value, origin, addressSize, Option.map_some, Option.getD_some,
          here, this]

theorem effective {env : Env} {e : AddrExpr} (ok : Encodable e)
    (gprs : ∀ g, r.gpr.get (gpr g) = k.regs.get64 g) (rip : r.rip = p.upper.toBitVec) :
    Insn.effectiveAddress (address p e) env r = .ret ((e.interp k.regs p).zeroExtend 64, r) := by
  rw [← address_value ok gprs rip]
  show Prog.ret (Bits.zext 64 (Bits.zext 64 _), r) = _
  simp only [Bits.zext, BitVec.setWidth_eq]
  rfl

end

theorem unbased {seg : Seg} (h : seg = .ss ∨ seg = .ds) :
    Segmentation.longModeBase r seg = 0#64 := by
  rcases h with rfl | rfl <;> rfl

theorem segment_cases (e : AddrExpr) : segment e = .ss ∨ segment e = .ds := by
  unfold segment
  split <;> simp

/-! ## Registers -/

theorem get_set64 (g : Kraken.X64.Reg64s) (a b : Reg64) (v : BitVec 64) :
    (g.set64 a v).get64 b = if b = a then v else g.get64 b := by
  cases a <;> cases b <;> rfl

theorem low_bits (n : Nat) (v : BitVec 64) : Bits.zext n v = (v.drop 0).take n := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  simp [Bits.zext, BitVec.take, BitVec.drop, h]

theorem second_byte (v : BitVec 64) : Bits.slice v 8 8 = (v.drop 8).take 8 := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  simp [Bits.slice, Bits.zext, BitVec.take, BitVec.drop, h]
  omega

theorem write_low {n : Nat} (v : BitVec 64) (u : BitVec n) (h : n ≤ 64) :
    Bits.splice v 0 u = v.replaceLow u := by
  refine BitVec.eq_of_getLsbD_eq fun i l => ?_
  simp only [Bits.splice, Bits.slice, Bits.zext, BitVec.replaceLow, BitVec.append_eq, BitVec.drop,
    BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, l]
  by_cases low : i < n
  · simp [low, l]
  · simp [low, l, BitVec.getLsbD_of_ge u i (by omega)]
    rw [Nat.add_sub_cancel' (by omega)]
    simp [show i - n < 64 - n by omega, BitVec.getLsbD_eq_getElem l]

theorem write_second (v : BitVec 64) (u : BitVec 8) :
    Bits.splice v 8 u = v.replaceLow (BitVec.append u ((v.drop 0).take 8)) := by
  refine BitVec.eq_of_getLsbD_eq fun i l => ?_
  simp only [Bits.splice, Bits.slice, Bits.zext, BitVec.replaceLow, BitVec.append_eq, BitVec.drop,
    BitVec.take, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, l]
  by_cases a : i < 8
  · simp [a, show i < 16 by omega, l]
  · by_cases b : i < 16
    · simp [a, b, show i - 8 < 8 by omega, Nat.add_sub_cancel' (show 8 ≤ i by omega),
        show i - 8 < 64 by omega]
    · simp [a, b, show ¬ i - 8 < 8 by omega, BitVec.getLsbD_of_ge u (i - 8) (by omega),
        Nat.add_sub_cancel' (show 16 ≤ i by omega), show i - 16 < 48 by omega]

theorem read_register {env : Env} (g : Kraken.X64.Reg w)
    (gprs : ∀ g, r.gpr.get (gpr g) = k.regs.get64 g) :
    Insn.readReg (reg g) env r = .ret (word (k.regs.get g), r) := by
  cases g with
  | low g w =>
    have : Insn.readReg (reg (.low g w)) env r = .ret (Bits.zext _ (r.gpr.get (gpr g)), r) := rfl
    rw [this, gprs]
    cases w <;> exact congrArg (fun v => Prog.ret (v, r)) (low_bits _ _)
  | ah =>
    refine congrArg (fun v => Prog.ret (v, r)) ((second_byte _).trans ?_)
    exact congrArg (fun v => (BitVec.drop v 8).take 8) (gprs .rax)
  | bh =>
    refine congrArg (fun v => Prog.ret (v, r)) ((second_byte _).trans ?_)
    exact congrArg (fun v => (BitVec.drop v 8).take 8) (gprs .rbx)
  | ch =>
    refine congrArg (fun v => Prog.ret (v, r)) ((second_byte _).trans ?_)
    exact congrArg (fun v => (BitVec.drop v 8).take 8) (gprs .rcx)
  | dh =>
    refine congrArg (fun v => Prog.ret (v, r)) ((second_byte _).trans ?_)
    exact congrArg (fun v => (BitVec.drop v 8).take 8) (gprs .rdx)

/-- Writing a register gives registers that agree with Kraken's. -/
theorem write_register {env : Env} (g : Kraken.X64.Reg w) (v : BitVec w.bits)
    (gprs : ∀ g, r.gpr.get (gpr g) = k.regs.get64 g) :
    ∃ g', Insn.writeReg (reg g) (word v) env r = .ret ((), { r with gpr := g' }) ∧
      ∀ b, g'.get (gpr b) = (k.regs.set g v).get64 b := by
  have one {b : Reg64} {u u' : BitVec 64} (e : u = u') (c : Reg64) :
      (r.gpr.set (gpr b) u).get (gpr c) = (k.regs.set64 b u').get64 c := by
    subst e
    rw [Table.get_set, get_set64, ← gprs c]
    by_cases h : c = b
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      simpa using fun e => h (gpr_injective _ _ e)
  cases g with
  | low g w =>
    refine ⟨r.gpr.set (gpr g) (if (size w).bits <ᵇ 32 then Bits.splice (r.gpr.get (gpr g)) 0 (word v)
      else Bits.zext 64 (word v)), rfl, ?_⟩
    rw [gprs]
    cases w <;> refine one ?_
    · exact write_low _ _ (by decide)
    · exact write_low _ _ (by decide)
    · rfl
    · exact BitVec.setWidth_eq v
  | ah =>
    refine ⟨r.gpr.set (gpr .rax) (Bits.splice (r.gpr.get (gpr .rax)) 8 v), rfl, one ?_⟩
    rw [gprs]
    exact write_second _ _
  | bh =>
    refine ⟨r.gpr.set (gpr .rbx) (Bits.splice (r.gpr.get (gpr .rbx)) 8 v), rfl, one ?_⟩
    rw [gprs]
    exact write_second _ _
  | ch =>
    refine ⟨r.gpr.set (gpr .rcx) (Bits.splice (r.gpr.get (gpr .rcx)) 8 v), rfl, one ?_⟩
    rw [gprs]
    exact write_second _ _
  | dh =>
    refine ⟨r.gpr.set (gpr .rdx) (Bits.splice (r.gpr.get (gpr .rdx)) 8 v), rfl, one ?_⟩
    rw [gprs]
    exact write_second _ _

end Agree
