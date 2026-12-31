module

public import Agree.Converse.Flags

/-!
# Undefined flags after a shift

AF is undefined after a shift, and OF unless the count is one. A 32- or 64-bit shift is always by less than the
width, so CF is defined. The carry of an 8- or 16-bit shift by the width or more is left out: Doppio has no such
shift, and Rattle's model leaves it open on Intel's processors only.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation ShiftCountExpr)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x y : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop} {m : Kraken.MachineState MachineData} {n : Nat}

section
variable [Labels]

theorem shift_sets {u : ChipResult} (frees : Frees s u) {old : Flags} {n c : Nat} {a v : Bits n} {carry : Bool}
    {C O : Bool} (cf : carry = C) (of : c = 1 → (Bits.msb a != Bits.msb v) = O) :
    Sets s old (shiftFlags u a v c carry false true).write (Shifted v True C O c) := by
  refine (sets_leaving frees rfl).mono ?_
  rintro _ ⟨af, cf', of', rfl, carries, overflows⟩ g other
  rw [from_result]
  cases g with
  | cf => exact (carries trivial).trans cf.symm
  | pf | zf | sf => rfl
  | af => exact absurd (by simp) other
  | of =>
    by_cases one : c = 1
    · exact (overflows one).trans (of one).symm
    · exact absurd (by simp [one]) other

theorem Leaves.either {c : Prop} [Decidable c] {v : Bool} {f : Bool → Effects}
    (h : Leaves (if c then f v else .undefined f) m) : ∃ b, (c → b = v) ∧ Leaves (f b) m := by
  split at h
  · exact ⟨v, fun _ => rfl, h⟩
  · obtain ⟨b, h⟩ := h
    exact ⟨b, fun yes => absurd yes ‹¬c›, h⟩

/-- The outcomes of a shift that Kraken's model leaves open. -/
theorem shift_leaves {op : PlainShift} {g : Kraken.X64.Reg w} {c : ShiftCountExpr} {n : Nat}
    (e : c.interpMasked k p w = n) {v : w.type} (e' : k.regs.get g = v)
    (left : Leaves (outcomes (shiftOp op (.reg g) c) p k) m) :
    (n = 0 ∧ m = ⟨k.setReg g v, p.upper⟩) ∨
    (n ≠ 0 ∧ ∃ t, Shifted (shiftValue op v n) (n < w.bits ∨ op = .sar) (shiftCarry op v n)
      (shiftOverflow op v n) n t ∧ m = ⟨{ k.setReg g (shiftValue op v n) with status := t }, p.upper⟩) := by
  have start : ∃ rest, Leaves (if n == 0 then .done ⟨k.setReg g v, p.upper⟩ else rest) m ∧
      (Leaves rest m → ∃ t, Shifted (shiftValue op v n) (n < w.bits ∨ op = .sar) (shiftCarry op v n)
        (shiftOverflow op v n) n t ∧
        m = ⟨{ k.setReg g (shiftValue op v n) with status := t }, p.upper⟩) := by
    subst e e'
    cases op with
    | sar =>
      refine ⟨_, left, ?_⟩
      rintro ⟨af, left⟩
      obtain ⟨of, overflow, left⟩ := Leaves.either left
      exact ⟨_, ⟨af, _, of, rfl, fun _ => rfl, fun one => overflow (beq_iff_eq.2 one)⟩, left⟩
    | _ =>
      refine ⟨_, left, ?_⟩
      rintro ⟨af, left⟩
      obtain ⟨cf, carry, left⟩ := Leaves.either left
      obtain ⟨of, overflow, left⟩ := Leaves.either left
      exact ⟨_, ⟨af, cf, of, rfl, fun d => carry (d.resolve_right nofun),
        fun one => overflow (beq_iff_eq.2 one)⟩, left⟩
  obtain ⟨rest, left, use⟩ := start
  by_cases zero : n = 0
  · rw [ite_eq_left (by simp [zero])] at left
    exact .inl ⟨zero, left⟩
  · rw [ite_eq_right (by simp [zero])] at left
    exact .inr ⟨zero, use left⟩

theorem flags_sets {op : PlainShift} {old : Flags} {a : w.type} {n : Nat} {direct l : Bool} (pos : n ≠ 0)
    (small : n < w.bits) (shl : Frees s .shl) (shr : Frees s .shr) (sar : Frees s .sar)
    (free : op = .sar → l = true) (bound : op ≠ .sar → l = false) :
    Sets s old ((op.op.flags (word a) (word (shiftValue op a n)) n
      (op.op.carry (word a) (word (shiftValue op a n)) n) direct l).write)
      (Shifted (shiftValue op a n) True (shiftCarry op a n) (shiftOverflow op a n) n) := by
  have wide := wide w
  have carry {x : BitVec w.bits} : op.op.carry a x n = shiftCarry op a n :=
    shift_carry pos (.inl small) (by omega)
  have overflow : n = 1 → (Bits.msb a != Bits.msb (shiftValue op a n)) = shiftOverflow op a n := by
    rintro rfl; exact shift_overflow
  cases op with
  | sar =>
    obtain rfl := free rfl
    cases w <;> exact shift_sets sar carry overflow
  | shl =>
    obtain rfl := bound nofun
    cases w <;> exact shift_sets shl carry overflow
  | shr =>
    obtain rfl := bound nofun
    cases w <;> exact shift_sets shr carry overflow

theorem masked_small (wide : w = .W32 ∨ w = .W64) {c : ShiftCountExpr} : c.interpMasked k p w < w.bits := by
  rcases wide with rfl | rfl
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- **`shl`, `shr` and `sar` of a 32- or 64-bit register**: AF may take either value, and so may OF unless the
count is one. -/
theorem attains_shift {op : PlainShift} {g : Kraken.X64.Reg w} {c : ShiftCountExpr}
    (wide : w = .W32 ∨ w = .W64) :
    Attains (fun s => (Frees s .shl ∧ Frees s .shr ∧ Frees s .sar) ∧
        (s.config.cfg.profile .sarFreesOverflow).admits true) (fun _ => True) p (shiftOp op (.reg g) c)
      (.shift (.shift op.op (size w) (.inPlace (.reg (reg g))) (shiftCount p c) .set)) := by
  refine .intro (fun _ => id) fun s W k r x loose _ strict h calm says m left => ?_
  obtain ⟨⟨shl, shr, sar⟩, loose⟩ := loose
  refine .step rfl (.bind (Q := fun n r' y => n = c.interpMasked k p w ∧ r = r' ∧ x = y)
    (.of_runs strict calm (masked_count h.toHeld ⟨rfl, rfl, rfl⟩)) ?_)
  rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
  have small : c.interpMasked k p w < w.bits := masked_small wide
  have outcome := shift_leaves rfl rfl left
  generalize c.interpMasked k p w = n at small outcome ⊢
  have modify : s.Runs (shiftBy n (fun a => op.op.apply a n) (.inPlace (.reg (reg g)))) r x
      fun a r' y => word (k.regs.get g) = a ∧ x = y ∧
        Held s W p r x (k.setReg g (shiftValue op (k.regs.get g) n)) r' x := by
    refine .bind (h.readReg g (.bind ?_))
    show s.Runs (Insn.writeReg (reg g) (op.op.apply (word (k.regs.get g)) n)) r x _
    rw [shift_value]
    exact h.writeReg g _ fun r' h' => .done rfl ⟨rfl, rfl, h'⟩
  refine .bind (Q := fun _ r' y => r = r' ∧ x = y) (.of_runs strict calm (.when (fun _ => .done rfl ⟨rfl, rfl⟩)
    fun _ => ⟨rfl, rfl⟩)) ?_
  rintro _ _ _ _ ⟨rfl, rfl⟩
  refine .bind (.of_runs strict calm modify) ?_
  rintro _ r' _ calm ⟨rfl, rfl, h'⟩
  rcases outcome with ⟨rfl, rfl⟩ | ⟨pos, t, ⟨af, cf, of, rfl, carry, overflow⟩, rfl⟩
  · refine .done rfl calm (h'.ends ?_)
    rw [show shiftValue op (k.regs.get g) 0 = k.regs.get g by cases op <;> simp [shiftValue]]
  · rw [show (n != 0) = true by simpa using pos]
    refine .bind (Q := fun l r'' y => (op = .sar → l = true) ∧ (op ≠ .sar → l = false) ∧ r' = r'' ∧ x = y) ?_ ?_
    · cases op with
      | sar => exact can_shows loose calm ⟨fun _ => rfl, fun other => absurd rfl other, rfl, rfl⟩
      | _ =>
        refine .of_runs strict calm (runs_loose fun l long => ⟨nofun, fun _ => ?_, rfl, rfl⟩)
        cases l with
        | false => rfl
        | true =>
          have := (long rfl).resolve_right nofun
          rw [bits_size] at this
          omega
    · rintro l _ _ calm ⟨free, bound, rfl, rfl⟩
      show Can s (op.op.flags (word (k.regs.get g)) (op.op.apply (word (k.regs.get g)) n) n
        (op.op.carry (word (k.regs.get g)) (op.op.apply (word (k.regs.get g)) n) n) _ l).write r' x _
      rw [shift_value]
      exact h'.reach calm (flags_sets pos small shl shr sar free bound)
        ⟨af, cf, of, rfl, fun _ => carry (.inl small), overflow⟩ rfl

end
end Agree
