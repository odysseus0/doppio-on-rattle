module

public import Agree.Shifts
public import Agree.Moves

/-!
# Multiplication and division
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation Reg64)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop} {n : Nat}

/-! ## Numbers -/

theorem product_low (sign : Sign) (a b : Bits n) : Bits.slice (sign.product a b) 0 n = a * b := by
  have low : Bits.zext n (sign.product a b) = a * b := by
    rw [Bits.zext, Sign.product, BitVec.setWidth_mul _ _ (by omega)]
    congr 1 <;> cases sign <;> refine BitVec.eq_of_getLsbD_eq fun i h => ?_ <;>
      simp [Sign.extend, Bits.zext, Bits.sext, BitVec.getLsbD_signExtend, h] <;> omega
  rw [← low, Bits.slice, BitVec.ushiftRight_zero]

theorem signed_product (some : 0 < n) (a b : Bits n) :
    BitVec.toInt (Sign.signed.product a b) = BitVec.toInt a * BitVec.toInt b := by
  have abs (x : BitVec n) : x.toInt.natAbs ≤ 2 ^ (n - 1) := by
    have := x.toInt_lt
    have := x.le_toInt
    have : ((2 ^ (n - 1) : Nat) : Int) = 2 ^ (n - 1) := by simp
    omega
  have small : (BitVec.toInt a * BitVec.toInt b).natAbs ≤ 2 ^ (n - 1) * 2 ^ (n - 1) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (abs a) (abs b)
  have four : 2 ^ (2 * n) = 4 * (2 ^ (n - 1) * 2 ^ (n - 1)) := by
    rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have pos : 0 < 2 ^ (n - 1) * 2 ^ (n - 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  refine (BitVec.toInt_mul _ _).trans ?_
  have extend (x : Bits n) : BitVec.toInt (Sign.signed.extend (2 * n) x) = BitVec.toInt x :=
    BitVec.toInt_signExtend_of_le (by omega)
  rw [extend, extend, four]
  generalize 2 ^ (n - 1) * 2 ^ (n - 1) = m at *
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem zext_low (sign : Sign) (a b : Bits n) :
    Bits.zext n (sign.product a b) = a * b := by
  rw [← product_low sign, Bits.slice, BitVec.ushiftRight_zero]

theorem signed_overflow (some : 0 < n) (a b : Bits n) :
    Sign.signed.overflows n (Sign.signed.product a b) = ((a * b).signed != a.signed * b.signed) := by
  rw [Sign.overflows, zext_low, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne,
    ← BitVec.toInt_inj, signed_product some]
  rw [show BitVec.toInt (Sign.signed.extend (2 * n) (a * b)) = BitVec.toInt (a * b) from
    BitVec.toInt_signExtend_of_le (by omega)]
  rfl

theorem unsigned_product (a b : Bits n) :
    BitVec.toNat (Sign.unsigned.product a b) = BitVec.toNat a * BitVec.toNat b := by
  have := Nat.mul_lt_mul'' a.isLt b.isLt
  have two : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have extend (x : Bits n) : BitVec.toNat (Sign.unsigned.extend (2 * n) x) = BitVec.toNat x :=
    BitVec.toNat_setWidth_of_le (by omega)
  refine (BitVec.toNat_mul _ _).trans ?_
  rw [extend, extend, Nat.mod_eq_of_lt (by omega)]

theorem unsigned_overflow (a b : Bits n) :
    Sign.unsigned.overflows n (Sign.unsigned.product a b) =
      ((a * b).unsigned != a.unsigned * b.unsigned) := by
  rw [Sign.overflows, zext_low, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne,
    ← BitVec.toNat_inj, unsigned_product]
  rw [show BitVec.toNat (Sign.unsigned.extend (2 * n) (a * b)) = BitVec.toNat (a * b) from
    BitVec.toNat_setWidth_of_le (by omega)]
  simp only [BitVec.unsigned, ← Int.natCast_mul, Int.ofNat_inj]

theorem product_high (a b : Bits n) : Bits.slice (Sign.unsigned.product a b) n n =
    .ofInt n ((a.unsigned * b.unsigned) >>> n) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [Bits.slice, Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, unsigned_product]
  simp only [BitVec.unsigned, ← Int.natCast_mul]
  rfl

/-! ## Products -/

section
variable [Labels]

theorem product_writes {u : ChipResult} {a b : Bits n} {o : Bool} {old : Flags} :
    Writes s old (productFlags u a b o).write fun t => t.cf = o ∧ t.of = o :=
  writes_mono (writes_leaving rfl) fun _ keep => ⟨keep .cf (by simp), keep .of (by simp)⟩

omit [Labels] in
theorem product_status {k : MachineData} {c c' : Bool}
    (a : ∀ sf zf af pf, post ⟨{ k with status := ⟨c, pf, af, zf, sf, c⟩ }, p.upper⟩) (same : c' = c)
    {t : StatusFlags} (flags : t.cf = c' ∧ t.of = c') : post ⟨{ k with status := t }, p.upper⟩ := by
  obtain ⟨cf, pf, af, zf, sf, of⟩ := t
  obtain ⟨cf', of'⟩ := flags
  have cf' : cf = c := cf'.trans same
  have of' : of = c := of'.trans same
  subst cf'
  subst of'
  exact a sf zf af pf

omit [Labels] in
/-- The two results of an instruction, written another way. -/
theorem results {k : MachineData} {g g' : Kraken.X64.Reg w} {u u' v v' : w.type} {t : StatusFlags}
    (e : u' = u) (e' : v' = v)
    (a : post ⟨{ (k.setReg g u).setReg g' v with status := t }, p.upper⟩) :
    post ⟨{ (k.setReg g u').setReg g' v' with status := t }, p.upper⟩ := by
  subst e; subst e'; exact a

def mulInstr (p : Std.Rco Int64) : {w : Width} → RegOrMem w → Option Instr
  | .W32, o => some (.arithmetic (.mul .unsigned .b32 (regMem p o) .set))
  | .W64, o => some (.arithmetic (.mul .unsigned .b64 (regMem p o) .set))
  | _, _ => none

theorem covers_mul {o : RegOrMem w} {i : Instr} (t : mulInstr p o = some i) (ok : Fine o) :
    Covers p (.mul o) i := by
  intro s late W post k r x h _ a
  unfold mulInstr at t
  split at t <;> cases t
  all_goals
    rename_i o _
    replace a : Allows W post (o.interp k p fun b k =>
        let a := k.regs.get (.low .rax (widthOf o))
        .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
          .done ⟨{ ((k.setReg (.low .rax (widthOf o)) (a * b)).setReg (.low .rdx (widthOf o))
            (.ofInt _ ((a.unsigned * b.unsigned) >>> (widthOf o).bits))) with
            status := ⟨(a * b).unsigned != a.unsigned * b.unsigned, pf, af, zf, sf,
              (a * b).unsigned != a.unsigned * b.unsigned⟩ }, p.upper⟩) := a
    refine .bind (.done rfl (.bind (h.readReg (.low .rax (widthOf o)) (.bind ?_))))
    refine h.read ok a fun b y h a => ?_
    refine .bind (h.writeReg (.low .rax (widthOf o)) _ fun r' h => .bind ?_)
    refine h.writeReg (.low .rdx (widthOf o)) _ fun r' h => ?_
    refine h.finish product_writes fun t flags => ?_
    generalize k.regs.get (.low .rax (widthOf o)) = u at a flags ⊢
    refine product_status (c' := _) (c := _) (fun sf zf af pf => ?_) (unsigned_overflow u b) flags
    exact results (product_low .unsigned u b) (product_high u b) (a sf zf af pf)

/-- Two operands, or three of which the last is a constant. -/
def imulInstr (p : Std.Rco Int64) : {w : Width} → Option (RegOrMem w) → RegOrMem w → Operand w →
    Option Instr
  | .W32, none, .reg (.low g _), .regOrMem o =>
    some (.arithmetic (.imul .b32 (.inPlace (gpr g)) (regMem p o) .set))
  | .W64, none, .reg (.low g _), .regOrMem o =>
    some (.arithmetic (.imul .b64 (.inPlace (gpr g)) (regMem p o) .set))
  | .W32, some (.reg (.low g _)), o, .imm v =>
    some (.arithmetic (.imulImm .b32 (gpr g) (regMem p o) (constant p .W32 v) .set))
  | .W64, some (.reg (.low g _)), o, .imm v =>
    some (.arithmetic (.imulImm .b64 (gpr g) (regMem p o) (constant p .W64 v) .set))
  | _, _, _, _ => none

theorem runs_low {n : Nat} {u v : Bits n} {Q : Bits n → Regs → InstrState → Prop} (some : 0 < n)
    (h : Held s W p r₀ x₀ k r x)
    (K : ∀ r' t, Held s W p r₀ x₀ { k with status := t } r' x →
      (t.cf = ((u * v).signed != u.signed * v.signed) ∧
        t.of = ((u * v).signed != u.signed * v.signed)) → Q (u * v) r' x) :
    s.Runs (lowProduct .set u v) r x Q := by
  refine .bind (product_writes r x _ rfl fun t flags => .done rfl ?_)
  rw [product_low]
  rw [signed_overflow some] at flags
  refine K _ t (h.setFlags ?_) flags
  rw [show r.flags = _ from h.rel.flags]
  rfl

theorem covers_imul {d : Option (RegOrMem w)} {l : RegOrMem w} {o : Operand w} {i : Instr}
    (t : imulInstr p d l o = some i) (ok : Fine l) (ok' : FineSource o) :
    Covers p (.imul d l o) i := by
  intro s late W post k r x h _ a
  unfold imulInstr at t
  split at t <;> cases t
  · rename_i g o _
    replace a : Allows W post (o.interp k p fun v k =>
        let u := k.regs.get (.low g .W32)
        let c := (u * v).signed != u.signed * v.signed
        .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
          .done ⟨{ k.setReg (.low g .W32) (u * v) with status := ⟨c, pf, af, zf, sf, c⟩ },
            p.upper⟩) := by cases o <;> exact a
    refine .bind (.done rfl (.bind (h.readReg (.low g .W32) (.bind (h.read ok' a fun v y h a => ?_)))))
    refine .bind (runs_low (n := 32) (by decide) h.toHeld fun r' t h flags => ?_)
    exact h.writeReg (.low g .W32) _ fun r' h => h.ends (product_status a rfl flags)
  · rename_i g o _
    replace a : Allows W post (o.interp k p fun v k =>
        let u := k.regs.get (.low g .W64)
        let c := (u * v).signed != u.signed * v.signed
        .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
          .done ⟨{ k.setReg (.low g .W64) (u * v) with status := ⟨c, pf, af, zf, sf, c⟩ },
            p.upper⟩) := by cases o <;> exact a
    refine .bind (.done rfl (.bind (h.readReg (.low g .W64) (.bind (h.read ok' a fun v y h a => ?_)))))
    refine .bind (runs_low (n := 64) (by decide) h.toHeld fun r' t h flags => ?_)
    exact h.writeReg (.low g .W64) _ fun r' h => h.ends (product_status a rfl flags)
  · rename_i g o v _
    replace a : Allows W post (o.interp k p fun u k =>
        let v := constant p .W32 v
        let c := (u * v).signed != u.signed * v.signed
        .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
          .done ⟨{ k.setReg (.low g .W32) (u * v) with status := ⟨c, pf, af, zf, sf, c⟩ },
            p.upper⟩) := a
    refine .bind (.done rfl (.bind (h.read ok a fun u y h a => .bind ?_)))
    refine runs_low (n := 32) (by decide) h.toHeld fun r' t h flags => ?_
    exact h.writeReg (.low g .W32) _ fun r' h => h.ends (product_status a rfl flags)
  · rename_i g o v _
    replace a : Allows W post (o.interp k p fun u k =>
        let v := constant p .W64 v
        let c := (u * v).signed != u.signed * v.signed
        .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
          .done ⟨{ k.setReg (.low g .W64) (u * v) with status := ⟨c, pf, af, zf, sf, c⟩ },
            p.upper⟩) := a
    refine .bind (.done rfl (.bind (h.read ok a fun u y h a => .bind ?_)))
    refine runs_low (n := 64) (by decide) h.toHeld fun r' t h flags => ?_
    exact h.writeReg (.low g .W64) _ fun r' h => h.ends (product_status a rfl flags)

/-! ## Division -/

omit [Labels] in
/-- The double-width dividend, at the width that Rattle's model divides at. -/
theorem dividend (hi lo : Bits n) :
    BitVec.toNat (Sign.unsigned.magnitude (2 * n + 1) (hi ++ lo)) =
      BitVec.toNat hi * 2 ^ n + BitVec.toNat lo := by
  refine (BitVec.toNat_setWidth_of_le (by omega)).trans ?_
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

omit [Labels] in
theorem divisor (b : Bits n) :
    BitVec.toNat (Sign.unsigned.magnitude (2 * n + 1) b) = BitVec.toNat b :=
  BitVec.toNat_setWidth_of_le (by omega)

omit [Labels] in
theorem low_part {m : Nat} (x : Bits m) (v : Nat) (e : BitVec.toNat x = v) :
    Bits.zext n x = BitVec.ofNat n v := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, e]

omit [Labels] in
theorem fits {m : Nat} (x : Bits m) (le : n ≤ m) (v : Nat) (e : BitVec.toNat x = v)
    (small : v < 2 ^ n) : Sign.unsigned.overflows n x = false := by
  rw [Sign.overflows, bne_eq_false_iff_eq]
  refine BitVec.eq_of_toNat_eq ?_
  refine (BitVec.toNat_setWidth_of_le le).trans ?_
  rw [Bits.zext, BitVec.toNat_setWidth, e, Nat.mod_eq_of_lt small]

/-- A division that Kraken's model allows, in Rattle's model. The quotient is `q` and the remainder
is `m`. -/
theorem quotient {hi lo b : Bits n}
    (some : BitVec.toNat b ≠ 0)
    (small : (BitVec.toNat hi * 2 ^ n + BitVec.toNat lo) / BitVec.toNat b < 2 ^ n) :
    let q := Sign.unsigned.magnitude (2 * n + 1) (hi ++ lo) / Sign.unsigned.magnitude (2 * n + 1) b
    let m := Sign.unsigned.magnitude (2 * n + 1) (hi ++ lo) % Sign.unsigned.magnitude (2 * n + 1) b
    (BitVec.toNat b == 0 || Sign.unsigned.overflows n q) = false ∧
      Bits.zext n q = .ofNat n ((BitVec.toNat hi * 2 ^ n + BitVec.toNat lo) / BitVec.toNat b) ∧
      Bits.zext n m = .ofNat n ((BitVec.toNat hi * 2 ^ n + BitVec.toNat lo) % BitVec.toNat b) := by
  intro q m
  have eq : BitVec.toNat q = (BitVec.toNat hi * 2 ^ n + BitVec.toNat lo) / BitVec.toNat b :=
    (BitVec.toNat_udiv ..).trans (by rw [dividend, divisor])
  have em : BitVec.toNat m = (BitVec.toNat hi * 2 ^ n + BitVec.toNat lo) % BitVec.toNat b :=
    (BitVec.toNat_umod ..).trans (by rw [dividend, divisor])
  refine ⟨?_, low_part q _ eq, low_part m _ em⟩
  rw [fits q (by omega) _ eq small, beq_false_of_ne some]
  rfl

def divInstr (p : Std.Rco Int64) : {w : Width} → RegOrMem w → Option Instr
  | .W32, o => some (.arithmetic (.div .unsigned .b32 (regMem p o) .set))
  | .W64, o => some (.arithmetic (.div .unsigned .b64 (regMem p o) .set))
  | _, _ => none

theorem undefined_writes {u : ChipResult} {operands : List (Bits n)} {old : Flags} :
    Writes s old (undefinedFlags u operands).write fun _ => True :=
  writes_mono (writes_leaving rfl) fun _ _ => trivial

/-- `Allows` rules out the divide error. -/
theorem Allows.divides {b : w.type} {q : Nat} {e : Effects}
    (a : Allows W post (if b == 0 || (BitVec.ofNat w.bits q).toNat != q then .divide_error else e)) :
    BitVec.toNat b ≠ 0 ∧ q < 2 ^ w.bits ∧ Allows W post e := by
  split at a
  · exact a.elim
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Ne, Classical.not_not] at h
    refine ⟨fun z => h.1 (BitVec.eq_of_toNat_eq (z.trans (by simp))), ?_, a⟩
    rw [← h.2]; exact BitVec.isLt _

theorem covers_div {o : RegOrMem w} {i : Instr} (t : divInstr p o = some i) (ok : Fine o) :
    Covers p (.div o) i := by
  intro s late W post k r x h _ a
  unfold divInstr at t
  split at t <;> cases t
  all_goals
    rename_i o _
    replace a : Allows W post (o.interp k p fun b k =>
        let n := BitVec.toNat (k.regs.get (.low .rdx (widthOf o))) * 2 ^ (widthOf o).bits +
          BitVec.toNat (k.regs.get (.low .rax (widthOf o)))
        if b == 0 || (BitVec.ofNat (widthOf o).bits (n / b.toNat)).toNat != n / b.toNat then
          .divide_error
        else .undefined fun status : StatusFlags =>
          .done ⟨{ (k.setReg (.low .rax (widthOf o)) (.ofNat _ (n / b.toNat))).setReg
            (.low .rdx (widthOf o)) (.ofNat _ (n % b.toNat)) with status }, p.upper⟩) := a
    refine .bind (.done rfl (.bind (h.readReg (.low .rdx (widthOf o)) (.bind
      (h.readReg (.low .rax (widthOf o)) ?_)))))
    refine .bind (h.read ok a fun b y h a => ?_)
    obtain ⟨some, small, a⟩ := Allows.divides a
    obtain ⟨fine, eq, em⟩ := quotient some small
    refine .bind (.done (when_false fine) ?_)
    refine .bind (h.writeReg (.low .rax (widthOf o)) _ fun r' h => .bind ?_)
    refine h.writeReg (.low .rdx (widthOf o)) _ fun r' h => ?_
    exact h.finish undefined_writes fun t _ => results eq em (a t)

end
end Agree
