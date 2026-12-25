module

public import Agree.Instructions
public import Agree.Arithmetic

/-!
# Shifts of a register

AF is undefined after a shift. So is OF, unless the count is one, and CF, if the count is not less
than the width.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem ShiftCountExpr StatusFlags Operation)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop} {n : Nat}

/-- The flags that a shift may leave, when `v` is the result. -/
def Shifted (v : BitVec n) (defined : Prop) (carry overflow : Bool) (c : Nat) (t : StatusFlags) :
    Prop :=
  ∃ af cf of, t = .from_result v { cf, af, of } ∧ (defined → cf = carry) ∧ (c = 1 → of = overflow)

section
variable [Labels]

theorem runs_quirk {q : Quirk} {Q : Bool → Regs → InstrState → Prop} (K : ∀ b, Q b r x) :
    s.Runs (Sem.quirk q) r x Q := by
  refine .bind (.done rfl ?_)
  dsimp only
  split
  · exact .bind (Runs.shows fun b => .done rfl (K _))
  · exact .done rfl (K _)

theorem runs_loose {op : PlainShift} {n c : Nat} {Q : Bool → Regs → InstrState → Prop}
    (K : ∀ b, (b = true → n ≤ c ∨ op = .sar) → Q b r x) : s.Runs (op.op.loose n c) r x Q := by
  cases op with
  | sar => exact Runs.shows fun b => K b fun _ => .inr rfl
  | _ =>
    show s.Runs (do return n ≤ᵇ c && (← quirk .longShiftFreesCarry)) r x Q
    exact .bind (runs_quirk fun b => .done rfl (K _ fun h => .inl (by simp at h; exact h.1)))

/-- The flags of a shift by `c`, as Rattle's model writes them. -/
theorem shift_writes {u : ChipResult} {old : Flags} {n c : Nat} {a v : Bits n} {carry fc fo : Bool}
    {C O : Bool} {D : Prop} (cf : D → fc = false ∧ carry = C) (of : c = 1 → (Bits.msb a != Bits.msb v) = O) :
    Writes s old (shiftFlags u a v c carry fc fo).write (Shifted v D C O c) := by
  refine writes_mono (writes_leaving rfl) fun t keep => ⟨t.af, t.cf, t.of, ?_, fun h => ?_, fun h => ?_⟩
  · have e := from_result v { cf := t.cf, af := t.af, of := t.of } old
    have pf := keep .pf (by cases fc <;> cases fo <;> cases c == 1 <;> simp_all)
    have zf := keep .zf (by cases fc <;> cases fo <;> cases c == 1 <;> simp_all)
    have sf := keep .sf (by cases fc <;> cases fo <;> cases c == 1 <;> simp_all)
    have h := congrArg statusOf e
    refine .trans ?_ h.symm
    exact congr (congr (congr (congr (congr (congrArg StatusFlags.mk rfl) pf) rfl) zf) sf) rfl
  · obtain ⟨rfl, rfl⟩ := cf h
    exact keep .cf (by cases fo <;> cases c == 1 <;> simp)
  · subst h
    exact (keep .of (by cases fc <;> cases fo <;> simp)).trans (of rfl)

def shiftCount (p : Std.Rco Int64) : ShiftCountExpr → ShiftCount
  | .cl => .cl
  | .imm8 v => .imm ((v.interp! p).toBitVec.take 8)

theorem count_field (w : Width) (b : BitVec 8) : Bits.field b 0 (countBits (size w)) =
    b.toNat &&& match w with | .W64 => 0x3f | _ => 0x1f := by
  cases w <;> simp only [size, countBits, Bits.field, Bits.slice, Bits.zext, Bits.toNat,
    BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
  · exact (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
  · exact (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
  · exact (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
  · exact (Nat.and_two_pow_sub_one_eq_mod _ 6).symm

theorem masked_count {c : ShiftCountExpr} (h : Held s W p r₀ x₀ k r x)
    {Q : Nat → Regs → InstrState → Prop} (K : Q (c.interpMasked k p w) r x) :
    s.Runs ((shiftCount p c).masked (size w)) r x Q := by
  cases c with
  | cl =>
    refine .bind (h.readReg (.low .rcx .W8) (.done rfl ?_))
    refine Eq.mp (congrArg (Q · r x) ?_) K
    refine (count_field w _).symm.trans (congrArg (Bits.field · 0 (countBits (size w))) ?_)
    exact low_bits 8 (k.regs.get64 .rcx)
  | imm8 v =>
    refine .bind (.done rfl (.done rfl ?_))
    exact Eq.mp (congrArg (Q · r x) (count_field w _).symm) K

def shiftOp : PlainShift → RegOrMem w → ShiftCountExpr → Operation w
  | .shl => .shl | .shr => .shr | .sar => .sar

/-- The value, the carry and the overflow flag of a shift that is not too long. -/
def shiftValue (op : PlainShift) (a : BitVec n) (c : Nat) : BitVec n :=
  match op with
  | .shl => a <<< c
  | .shr => a.ushiftRight c
  | .sar => a.sshiftRight c

def shiftCarry (op : PlainShift) (a : BitVec n) (c : Nat) : Bool :=
  match op with
  | .shl => (a <<< (c - 1)).msb
  | .shr => a.getLsbD (c - 1)
  | .sar => (a.sshiftRight (c - 1)).getLsbD 0

def shiftOverflow (op : PlainShift) (a : BitVec n) (c : Nat) : Bool :=
  match op with
  | .shl => (a <<< c).msb != a.msb
  | .shr => a.msb
  | .sar => false

theorem shift_value {op : PlainShift} {a : w.type} {c : Nat} :
    op.op.apply (word a) c = word (shiftValue op a c) := by
  have shl {n : Nat} (a : BitVec n) : a <<< min c n = a <<< c := by
    by_cases h : c ≤ n
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), BitVec.shiftLeft_eq_zero (by omega),
        BitVec.shiftLeft_eq_zero (by omega)]
  cases op with
  | shl => cases w <;> exact shl a
  | _ => cases w <;> rfl

theorem msb_bit (a : BitVec n) : Bits.msb a = a.msb := (BitVec.msb_eq_getLsbD_last a).symm

theorem shift_carry {op : PlainShift} {a x : BitVec n} {c : Nat} (pos : c ≠ 0)
    (d : c < n ∨ op = .sar) (some : 0 < n) : op.op.carry a x c = shiftCarry op a c := by
  cases op with
  | shl =>
    have small : c < n := d.resolve_right nofun
    show (c ≤ᵇ n && a.getLsbD (n - c)) = (a <<< (c - 1)).msb
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    have : n - 1 - (c - 1) = n - c := by omega
    rw [this]
    have : (c ≤ᵇ n) = true := leb_iff.2 (by omega)
    rw [this, decide_eq_true (show n - 1 < n by omega),
      decide_eq_false (show ¬n - 1 < c - 1 by omega)]
    rfl
  | shr => rfl
  | sar =>
    show a.getLsbD (min (c - 1) (n - 1)) = (a.sshiftRight (c - 1)).getLsbD 0
    rw [BitVec.getLsbD_sshiftRight, Nat.add_zero, decide_eq_false (show ¬n ≤ 0 by omega)]
    by_cases h : c - 1 < n
    · rw [Nat.min_eq_left (by omega), if_pos h]; rfl
    · rw [Nat.min_eq_right (by omega), if_neg h, BitVec.msb_eq_getLsbD_last]; rfl

theorem shift_overflow {op : PlainShift} {a : BitVec n} (wide : 5 ≤ n) :
    (Bits.msb a != Bits.msb (shiftValue op a 1)) = shiftOverflow op a 1 := by
  rw [msb_bit, msb_bit]
  cases op with
  | shl => exact bne_comm
  | shr =>
    show (a.msb != (a.ushiftRight 1).msb) = a.msb
    have : (a.ushiftRight 1).msb = false := by
      show (a >>> 1).msb = false
      rw [BitVec.msb_ushiftRight]; simp
    simp [this]
  | sar => simp [shiftValue, shiftOverflow, BitVec.msb_sshiftRight]

theorem Allows.either {c : Prop} [Decidable c] {v : Bool} {f : Bool → Effects}
    (a : Allows W post (if c then f v else .undefined f)) (b : Bool) (e : c → b = v) :
    Allows W post (f b) := by
  split at a
  · exact e ‹c› ▸ a
  · exact a b

/-- What Kraken's model leaves open after a shift. -/
theorem shift_outcomes {op : PlainShift} {g : Kraken.X64.Reg w} {c : ShiftCountExpr} {m : Nat}
    (e : c.interpMasked k p w = m) {v : w.type} (e' : k.regs.get g = v)
    (a : Allows W post (outcomes (shiftOp op (.reg g) c) p k)) :
    (m = 0 → post ⟨k.setReg g v, p.upper⟩) ∧
    (m ≠ 0 → ∀ t, Shifted (shiftValue op v m) (m < w.bits ∨ op = .sar) (shiftCarry op v m)
      (shiftOverflow op v m) m t →
      post ⟨{ k.setReg g (shiftValue op v m) with status := t }, p.upper⟩) := by
  have start : ∃ rest, Allows W post (if m == 0 then .done ⟨k.setReg g v, p.upper⟩ else rest) ∧
      (Allows W post rest → ∀ t, Shifted (shiftValue op v m) (m < w.bits ∨ op = .sar)
        (shiftCarry op v m) (shiftOverflow op v m) m t →
        post ⟨{ k.setReg g (shiftValue op v m) with status := t }, p.upper⟩) := by
    subst e e'
    cases op with
    | sar =>
      refine ⟨_, a, ?_⟩
      rintro a _ ⟨af, cf, of, rfl, carry, overflow⟩
      obtain rfl := carry (.inr rfl)
      exact Allows.either (a af) of fun h => overflow (eq_of_beq h)
    | _ =>
      refine ⟨_, a, ?_⟩
      rintro a _ ⟨af, cf, of, rfl, carry, overflow⟩
      have a := Allows.either (a af) cf fun h => carry (.inl h)
      exact Allows.either a of fun h => overflow (eq_of_beq h)
  obtain ⟨rest, a, use⟩ := start
  refine ⟨fun h => ?_, fun h => use ?_⟩
  · rw [if_pos (by simp [h])] at a
    exact a
  · rwa [if_neg (by simp [h])] at a

theorem flags_writes {op : PlainShift} {old : Flags} {a : w.type} {m : Nat} {direct loose : Bool}
    (pos : m ≠ 0) (long : loose = true → (size w).bits ≤ m ∨ op = .sar) :
    Writes s old ((op.op.flags (word a) (word (shiftValue op a m)) m
      (op.op.carry (word a) (word (shiftValue op a m)) m) direct loose).write)
      (Shifted (shiftValue op a m) (m < w.bits ∨ op = .sar) (shiftCarry op a m)
        (shiftOverflow op a m) m) := by
  have wide := wide w
  have carry {x : BitVec w.bits} (d) : op.op.carry a x m = shiftCarry op a m :=
    shift_carry pos d (by omega)
  have overflow : m = 1 → (Bits.msb a != Bits.msb (shiftValue op a m)) = shiftOverflow op a m := by
    rintro rfl; exact shift_overflow wide
  cases op with
  | sar => cases w <;> exact shift_writes (fun d => ⟨rfl, carry d⟩) overflow
  | _ =>
    have never (d : m < w.bits ∨ False) : loose = false := by
      rw [bits_size] at long
      cases loose with
      | false => rfl
      | true =>
        have := d.resolve_right id
        have := (long rfl).resolve_right nofun
        omega
    cases w <;> exact shift_writes (fun d => ⟨never (d.imp_right nofun), carry d⟩) overflow

theorem covers_shift {op : PlainShift} {g : Kraken.X64.Reg w} {c : ShiftCountExpr} :
    Covers p (shiftOp op (.reg g) c)
      (.shift (.shift op.op (size w) (.inPlace (.reg (reg g))) (shiftCount p c) .set)) := by
  intro s late W post k r x h _ a
  refine .bind (.done rfl (.bind (masked_count h.toHeld ?_)))
  generalize e : c.interpMasked k p w = m
  obtain ⟨zero, more⟩ := shift_outcomes e rfl a
  have pos : 0 < w.bits := by cases w <;> decide
  have modify {Q : Bits (size w).bits → Regs → InstrState → Prop}
      (K : ∀ r', Held s W p r x (k.setReg g (shiftValue op (k.regs.get g) m)) r' x →
        Q (word (k.regs.get g)) r' x) :
      s.Runs (shiftBy m (fun a => op.op.apply a m) (.inPlace (.reg (reg g)))) r x Q := by
    refine .bind (h.readReg g (.bind ?_))
    show s.Runs (Insn.writeReg (reg g) (op.op.apply (word (k.regs.get g)) m)) r x _
    rw [shift_value]
    exact h.writeReg g _ fun r' h' => .done rfl (K r' h')
  refine .bind ?_
  refine .when (fun _ => .done rfl ?_) fun _ => ?_
  all_goals
    refine .bind (modify fun r' h' => ?_)
    refine .when (fun h => ?_) fun h => ?_
    · have nonzero : m ≠ 0 := by simpa using h
      refine .bind (runs_loose fun loose long => ?_)
      show s.Runs (op.op.flags (word (k.regs.get g)) (op.op.apply (word (k.regs.get g)) m) m
        (op.op.carry (word (k.regs.get g)) (op.op.apply (word (k.regs.get g)) m) m)
        _ loose).write r' x _
      rw [shift_value]
      exact h'.finish (flags_writes nonzero long) (more nonzero)
    · obtain rfl : m = 0 := by simpa using h
      refine h'.ends ?_
      rw [show shiftValue op (k.regs.get g) 0 = k.regs.get g by cases op <;> simp [shiftValue]]
      exact zero rfl

end
end Agree
