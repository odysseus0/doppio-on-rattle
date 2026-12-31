module

public import Agree.Converse.Cases

/-!
# Undefined flags on a processor that Rattle's model lists by name

AF is undefined after every instruction of Doppio that leaves a flag undefined. On a processor that Rattle's model
lists by name AF is the processor's own function of the operands and the old flags (`settled_of_measured`). So from
each state one of the two values that Kraken's model allows does not occur (`af_looser_measured`, and
`bsr_looser_measured` for `bsr` on AMD's processors). The operands here are registers.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem Operand StatusFlags Operation ShiftCountExpr)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x y : InstrState} {k : MachineData} {w : Width} {n : Nat}

/-- However the computation goes, it leaves AF at `b`. -/
def SetsAf (s : WpEnv) (c : Sem Unit) (b : Bool) : Prop := ∀ r x, s.Runs c r x fun _ r' _ => r'.flags.af = b

/-- The processor's own value of AF. -/
def ownAf (s : WpEnv) (u : ChipResult) (operands : List (Bits n)) : Bool :=
  (Flags.ofBits (s.env.cpu.result u 64 (s.env.start.flags.toBits.toNat :: n :: operands.map Bits.toNat))).get .af

theorem undefine_af {u : ChipResult} (settled : Settled s u) {operands : List (Bits n)} {free : List Flag}
    (among : free ∈ [[.af], [.af, .of], [.pf, .af, .zf, .sf], [.cf, .pf, .af, .zf, .sf, .of],
      [.cf, .pf, .af, .sf, .of]]) :
    SetsAf s (Sem.undefine u operands free) (ownAf s u operands) := by
  refine fun r x => .bind ⟨trivial, fun b ok => ?_⟩
  cases b with
  | true => rw [settled] at ok; cases ok
  | false =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl <;> exact @rfl Bool (ownAf s u operands)

theorem leaving_af {u : ChipResult} (settled : Settled s u) {set : Flags → Flags} {operands : List (Bits n)}
    {free : List Flag} (among : free ∈ [[.af], [.af, .of], [.pf, .af, .zf, .sf], [.cf, .pf, .af, .zf, .sf, .of],
      [.cf, .pf, .af, .sf, .of]]) :
    SetsAf s (FlagChange.leaving set free u operands).write (ownAf s u operands) :=
  fun _ _ => .bind (.done rfl (undefine_af settled among _ _))

section
variable [Labels]

/-- If Rattle's instruction always leaves AF at one value, and Kraken's model allows both, then it allows more. -/
theorem looser_of_af {op : Operation w} {i : Instr} {b : Bool}
    (run : s.Runs i.dispatch r x fun _ r' _ => r'.flags.af = b)
    (both : ∃ m, Leaves (outcomes op p k) m ∧ m.data.status.af = !b) :
    ∃ m, Leaves (outcomes op p k) m ∧ ¬ Can s i.dispatch r x fun _ r' y => Ends s W (· = m) r x r' y := by
  obtain ⟨m, left, other⟩ := both
  refine ⟨m, left, fun can => ?_⟩
  obtain ⟨_, r', y, ends, is⟩ := can.runs run
  obtain ⟨k', pc, rfl, rel, _⟩ := ends.outcome
  rw [show r'.flags = _ from rel.flags] at is
  have is : k'.status.af = b := is
  rw [show k'.status.af = !b from other] at is
  cases b <;> cases is

/-- The instructions of Doppio that leave a flag undefined, with registers as operands. A shift must not be by zero,
and a division must have a quotient. -/
inductive LeavesAf (p : Std.Rco Int64) (k : MachineData) : {w : Width} → Operation w → Instr → Prop
  | and {w : Width} (g g' : Kraken.X64.Reg w) : LeavesAf p k (.and (.reg g) (.regOrMem (.reg g')))
      (.arithmetic (.alu .and (size w) (.inPlace (.reg (reg g) (.reg (reg g')))) .set))
  | or {w : Width} (g g' : Kraken.X64.Reg w) : LeavesAf p k (.or (.reg g) (.regOrMem (.reg g')))
      (.arithmetic (.alu .or (size w) (.inPlace (.reg (reg g) (.reg (reg g')))) .set))
  | xor {w : Width} (g g' : Kraken.X64.Reg w) : LeavesAf p k (.xor (.reg g) (.regOrMem (.reg g')))
      (.arithmetic (.alu .xor (size w) (.inPlace (.reg (reg g) (.reg (reg g')))) .set))
  | test {w : Width} (g g' : Kraken.X64.Reg w) : LeavesAf p k (.test (.reg g) (.regOrMem (.reg g')))
      (.arithmetic (.test (size w) (.reg (reg g)) (.reg (reg g'))))
  | shift {w : Width} (op : PlainShift) (g : Kraken.X64.Reg w) (c : ShiftCountExpr) (wide : w = .W32 ∨ w = .W64)
      (some : c.interpMasked k p w ≠ 0) : LeavesAf p k (shiftOp op (.reg g) c)
      (.shift (.shift op.op (size w) (.inPlace (.reg (reg g))) (shiftCount p c) .set))
  | mul {w : Width} (g : Kraken.X64.Reg w) {i : Instr} (t : mulInstr p (.reg g) = some i) :
      LeavesAf p k (.mul (.reg g)) i
  | imul {w : Width} (g g' : Kraken.X64.Reg w) {i : Instr}
      (t : imulInstr p none (.reg g) (.regOrMem (.reg g')) = some i) :
      LeavesAf p k (.imul none (.reg g) (.regOrMem (.reg g'))) i
  | div {w : Width} (g : Kraken.X64.Reg w) {i : Instr} (t : divInstr p (.reg g) = some i) {W : BitVec 64 → Prop}
      (says : Allows W (fun _ => True) (outcomes (.div (.reg g)) p k)) : LeavesAf p k (.div (.reg g)) i

theorem logic_af (settled : Settled s .logic) (h : At s late W p r x k r x) {f : {n : Nat} → Bits n → Bits n → Bits n}
    (same : ∀ a b : w.type, f (word a) (word b) = word (f (n := w.bits) a b)) {g g' : Kraken.X64.Reg w} :
    ∃ b, s.Runs (do
      let b ← Ndd.readSource (.inPlace (RmwOperands.reg (reg g) (.reg (reg g'))))
      Ndd.modifyWithFlags (Ndd.dest (.inPlace (RmwOperands.reg (reg g) (.reg (reg g'))))) (fun a => f a b) fun _ x =>
        (logicFlags x).write) r x fun _ r' _ => r'.flags.af = b := by
  refine ⟨ownAf s .logic [f (word (k.regs.get g)) (word (k.regs.get g'))], ?_⟩
  refine .bind (h.readReg g' (.bind (.done rfl (.bind (.bind (h.readReg g (.bind ?_)))))))
  show s.Runs (Insn.writeReg (reg g) (f (word (k.regs.get g)) (word (k.regs.get g')))) r x _
  rw [same]
  refine h.writeReg g _ fun r' _ => .done rfl ?_
  rw [← same]
  exact leaving_af settled (.head _) r' x

def shiftResult : PlainShift → ChipResult
  | .shl => .shl
  | .shr => .shr
  | .sar => .sar

theorem shift_writes_af {op : PlainShift} (settled : ∀ u ∈ [ChipResult.shl, .shr, .sar], Settled s u) {a v : Bits n}
    {c : Nat} {carry direct l : Bool} (bound : op ≠ .sar → l = false) :
    SetsAf s (op.op.flags a v c carry direct l).write (ownAf s (shiftResult op) [a, v, Bits.ofNat n c]) := by
  cases op with
  | sar =>
    show SetsAf s (shiftFlags .sar a v c carry false l).write _
    unfold shiftFlags
    cases l <;> cases c != 1 <;> exact leaving_af (settled _ (by simp)) (by simp)
  | shl =>
    obtain rfl := bound nofun
    show SetsAf s (shiftFlags .shl a v c carry false true).write _
    unfold shiftFlags
    cases c != 1 <;> exact leaving_af (settled _ (by simp)) (by simp)
  | shr =>
    obtain rfl := bound nofun
    show SetsAf s (shiftFlags .shr a v c carry false true).write _
    unfold shiftFlags
    cases c != 1 <;> exact leaving_af (settled _ (by simp)) (by simp)

theorem Leaves.some {P : Kraken.MachineState MachineData → Prop} {c : Prop} [Decidable c] {v : Bool}
    {f : Bool → Effects}
    (h : ∀ b, ∃ m, Leaves (f b) m ∧ P m) : ∃ m, Leaves (if c then f v else .undefined f) m ∧ P m := by
  split
  · exact h v
  · have ⟨m, left, here⟩ := h false
    exact ⟨m, ⟨false, left⟩, here⟩

theorem Leaves.divided {P : Kraken.MachineState MachineData → Prop} {post : Kraken.MachineState MachineData → Prop}
    {c : Prop} [Decidable c] {e : Effects} (says : Allows W post (if c then .divide_error else e))
    (h : ∃ m, Leaves e m ∧ P m) : ∃ m, Leaves (if c then .divide_error else e) m ∧ P m := by
  split
  · rename_i yes
    rw [ite_eq_left yes] at says
    exact says.elim
  · exact h

/-- Kraken's model allows either value of AF after a shift. -/
theorem shift_leaves_af {op : PlainShift} {g : Kraken.X64.Reg w} {c : ShiftCountExpr}
    (some : c.interpMasked k p w ≠ 0) (af : Bool) :
    ∃ m, Leaves (outcomes (shiftOp op (.reg g) c) p k) m ∧ m.data.status.af = af := by
  have start : ∃ first rest, outcomes (shiftOp op (.reg g) c) p k =
      (if c.interpMasked k p w == 0 then first else .undefined rest) ∧
        ∃ m, Leaves (rest af) m ∧ m.data.status.af = af := by
    cases op with
    | sar => exact ⟨_, _, rfl, Leaves.some fun of => ⟨_, rfl, rfl⟩⟩
    | _ => exact ⟨_, _, rfl, Leaves.some fun cf => Leaves.some fun of => ⟨_, rfl, rfl⟩⟩
  obtain ⟨first, rest, e, m, left, is⟩ := start
  rw [e, ite_eq_right (by simpa using some)]
  exact ⟨m, ⟨af, left⟩, is⟩

theorem shift_af (settled : ∀ u ∈ [ChipResult.shl, .shr, .sar], Settled s u) (h : At s late W p r x k r x)
    {op : PlainShift} {g : Kraken.X64.Reg w} {c : ShiftCountExpr} (wide : w = .W32 ∨ w = .W64)
    (some : c.interpMasked k p w ≠ 0) :
    ∃ b, s.Runs (Instr.shift (.shift op.op (size w) (.inPlace (.reg (reg g))) (shiftCount p c) .set)).dispatch r x
      fun _ r' _ => r'.flags.af = b := by
  have small : c.interpMasked k p w < w.bits := masked_small wide
  generalize count : c.interpMasked k p w = m at some small
  refine ⟨ownAf s (shiftResult op) [word (k.regs.get g), op.op.apply (word (k.regs.get g)) m, Bits.ofNat _ m], ?_⟩
  refine .bind (.done rfl (.bind (masked_count h.toHeld ?_)))
  rw [count]
  have modify {Q : Bits (size w).bits → Regs → InstrState → Prop} (K : ∀ r', Q (word (k.regs.get g)) r' x) :
      s.Runs (shiftBy m (fun a => op.op.apply a m) (.inPlace (.reg (reg g)))) r x Q := by
    refine .bind (h.readReg g (.bind ?_))
    show s.Runs (Insn.writeReg (reg g) (op.op.apply (word (k.regs.get g)) m)) r x _
    rw [shift_value]
    exact h.writeReg g _ fun r' _ => .done rfl (K r')
  refine .bind ?_
  refine .when (fun _ => .done rfl ?_) fun _ => ?_
  all_goals
    refine .bind (modify fun r' => ?_)
    refine .when (fun _ => ?_) fun h => absurd (by simpa using h) some
    refine .bind (runs_loose fun loose long => ?_)
    refine shift_writes_af settled (fun other => ?_) r' x
    cases loose with
    | false => rfl
    | true =>
      have := (long rfl).resolve_right other
      rw [bits_size] at this
      omega

/-- **On a processor that Rattle's model lists by name, Kraken's model allows more after each instruction that leaves
a flag undefined**: one of the two values of AF does not occur. -/
theorem af_looser_measured {family : Chip} (exact' : s.config.cfg.Exact (.measured family))
    (h : At s late W p r x k r x) {op : Operation w} {i : Instr} (leaves : LeavesAf p k op i) :
    ∃ m, Leaves (outcomes op p k) m ∧ ¬ Can s i.dispatch r x fun _ r' y => Ends s W (· = m) r x r' y := by
  cases leaves with
  | and g g' =>
    have ⟨b, run⟩ := logic_af (settled_of_measured exact' (.head _)) h (f := (· &&& ·))
      (fun a b => word_map (f := (· &&& ·))) (g := g) (g' := g')
    exact looser_of_af (.bind (.done rfl run)) ⟨_, ⟨!b, rfl⟩, rfl⟩
  | or g g' =>
    have ⟨b, run⟩ := logic_af (settled_of_measured exact' (.head _)) h (f := (· ||| ·))
      (fun a b => word_map (f := (· ||| ·))) (g := g) (g' := g')
    exact looser_of_af (.bind (.done rfl run)) ⟨_, ⟨!b, rfl⟩, rfl⟩
  | xor g g' =>
    have ⟨b, run⟩ := logic_af (settled_of_measured exact' (.head _)) h (f := (· ^^^ ·))
      (fun a b => word_map (f := (· ^^^ ·))) (g := g) (g' := g')
    exact looser_of_af (.bind (.done rfl run)) ⟨_, ⟨!b, rfl⟩, rfl⟩
  | test g g' => exact test_looser_measured exact' h
  | shift op g c wide some =>
    have settled : ∀ u ∈ [ChipResult.shl, .shr, .sar], Settled s u := fun u one => settled_of_measured exact' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl <;> simp [doppioResults])
    have ⟨b, run⟩ := shift_af settled h (op := op) (g := g) wide some
    exact looser_of_af run (shift_leaves_af some !b)
  | mul g t =>
    unfold mulInstr at t
    split at t <;> cases t
    all_goals
      rename_i g
      refine looser_of_af (b := ownAf s .mul [word (k.regs.get (.low .rax (widthOf (.reg g)))), word (k.regs.get g)]) ?_
        ⟨_, ⟨false, false, _, false, rfl⟩, rfl⟩
      refine .bind (.done rfl (.bind (h.readReg (.low .rax (widthOf (.reg g))) (.bind (h.readReg g ?_)))))
      refine .bind (h.writeReg (.low .rax (widthOf (.reg g))) _ fun r' h => .bind ?_)
      refine h.writeReg (.low .rdx (widthOf (.reg g))) _ fun r' h => ?_
      exact leaving_af (settled_of_measured (u := .mul) exact' (by simp [doppioResults])) (by simp) _ _
  | imul g g' t =>
    unfold imulInstr at t
    split at t <;> cases t
    case h_3 | h_4 => rename_i no _; cases no
    all_goals
      rename_i g _ _ e e'
      cases e
      cases e'
      refine looser_of_af (b := ownAf s .imul [word (k.regs.get (.low g (widthOf (.reg g')))), word (k.regs.get g')]) ?_
        ⟨_, ⟨false, false, _, false, rfl⟩, rfl⟩
      refine .bind (.done rfl (.bind (h.readReg (.low g (widthOf (.reg g'))) (.bind (h.readReg g' ?_)))))
      refine .bind (.bind (.mono (leaving_af (settled_of_measured (u := .imul) exact' (by simp [doppioResults]))
        (by simp) _ _) fun _ r' _ af => .done rfl ?_))
      exact .done rfl af
  | div g t says =>
    unfold divInstr at t
    split at t <;> cases t
    all_goals
      rename_i g
      replace says : Allows _ (fun _ => True)
        (let n := BitVec.toNat (k.regs.get (.low .rdx (widthOf (.reg g)))) * 2 ^ (widthOf (.reg g)).bits +
          BitVec.toNat (k.regs.get (.low .rax (widthOf (.reg g))))
        if k.regs.get g == 0 || (BitVec.ofNat (widthOf (.reg g)).bits (n / (k.regs.get g).toNat)).toNat !=
          n / (k.regs.get g).toNat then .divide_error
        else .undefined fun status : StatusFlags =>
          .done ⟨{ (k.setReg (.low .rax (widthOf (.reg g))) (.ofNat _ (n / (k.regs.get g).toNat))).setReg
            (.low .rdx (widthOf (.reg g))) (.ofNat _ (n % (k.regs.get g).toNat)) with status }, p.upper⟩) := says
      obtain ⟨some, small, -⟩ := Allows.divides says
      obtain ⟨fine, -, -⟩ := quotient some small
      refine looser_of_af (b := ownAf s .div [word (k.regs.get (.low .rdx (widthOf (.reg g)))) ++
        word (k.regs.get (.low .rax (widthOf (.reg g)))), Bits.zext _ (word (k.regs.get g))]) ?_ ?_
      · refine .bind (.done rfl (.bind (h.readReg (.low .rdx (widthOf (.reg g))) (.bind
          (h.readReg (.low .rax (widthOf (.reg g))) (.bind (h.readReg g ?_)))))))
        refine .bind (.done (when_false fine) (.bind (.done rfl (.bind (.done rfl ?_)))))
        exact leaving_af (settled_of_measured (u := .div) exact' (by simp [doppioResults])) (by simp) _ _
      · exact Leaves.divided says ⟨_, ⟨(⟨false, false, _, false, false, false⟩ : StatusFlags), rfl⟩, rfl⟩

/-- The same for `bsr` on an AMD processor. For Intel's see `bsr_looser_intel`. -/
theorem bsr_looser_measured {family : Chip} (exact' : s.config.cfg.Exact (.measured family))
    (amd : s.env.cpu.vendor = .amd) (h : At s late W p r x k r x) {g g' : Kraken.X64.Reg w} {i : Instr}
    (t : bsrInstr p g (.reg g') = some i) :
    ∃ m, Leaves (outcomes (.bsr g (.reg g')) p k) m ∧
      ¬ Can s i.dispatch r x fun _ r' y => Ends s W (· = m) r x r' y := by
  refine looser_of_af (b := ownAf s .bsr [word (k.regs.get g')]) ?_
    ⟨_, ⟨(⟨false, false, _, false, false, false⟩ : StatusFlags), rfl⟩, rfl⟩
  unfold bsrInstr at t
  split at t <;> cases t
  all_goals
    refine .bind (.done rfl (.bind (h.readReg g' (.bind (.mono index_flags fun _ r' y _ => ?_)))))
    let zero := Bits.toNat (word (k.regs.get g')) == 0
    refine .bind (.done rfl (.bind (.done (a := true) (r' := { r' with flags := r'.flags.set zero .zf }) ?_ ?_)))
    · show Prog.ret (s.env.cpu.hasQuirk .scanFreesFlags, _) = _
      rw [CpuModel.hasQuirk, amd]
      rfl
    · exact undefine_af (settled_of_measured (u := .bsr) exact' (by simp [doppioResults])) (by simp) _ _

end
end Agree
