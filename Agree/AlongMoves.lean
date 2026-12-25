module

public import Agree.AlongPlace
public import Agree.AlongLive
public import Kraken.X64.LabelSet

/-!
# An instruction at two addresses, with the next state moved

When a program is laid out a second time with some addresses moved, each of its instructions does the same to the
registers and the memory, and goes to the moved address. This needs that no constant of the instruction depends on the
place (`okInstr`), and that a `call` pushes an address that is not moved.
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label!)
open Kraken.X64
open ConLecheX86.Start.Safe (AllS)

/-! ## The forms of the constants -/

/-- `label(%rip)`, a number, or a register with a number. `F` says which labels may be named. -/
def okAddr (F : Kraken.Label → Bool) (a : AddrExpr) : Bool :=
  match a.base, a.disp with
  | some .rip, .sub (.label l) .after_current_instruction => F l
  | some (.reg _), .int64 _ | none, .int64 _ => true
  | _, _ => false

def okRM (F : Kraken.Label → Bool) {w : Width} : RegOrMem w → Bool
  | .reg _ => true
  | .mem a => okAddr F a

def okOperand (F : Kraken.Label → Bool) {w : Width} : Operand w → Bool
  | .regOrMem m => okRM F m
  | .imm (.int64 _) => true
  | _ => false

def okCount : ShiftCountExpr → Bool
  | .cl | .imm8 (.int64 _) => true
  | _ => false

/-- The operations that go on at the next instruction, with constants that do not depend on the place. -/
def okOp (F : Kraken.Label → Bool) {w : Width} : Operation w → Bool
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s | .or d s | .xor d s =>
    okRM F d && okOperand F s
  | .movzx d s | .movsx d s => okRM F d && okRM F s
  | .push s => okOperand F s
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d => okRM F d
  | .cmovcc _ _ s | .mul s | .div s | .bsr _ s => okRM F s
  | .lea _ a | .prefetch _ a => okAddr F a
  | .imul d s t => d.all (okRM F) && okRM F s && okOperand F t
  | .shl d c | .shr d c | .sar d c => okRM F d && okCount c
  | .bswap _ => true
  | .xchg d _ => okRM F d
  | _ => false

/-- The instructions of Doppio's text: a jump and a call name a label. -/
def okInstr (F : Kraken.Label → Bool) : Instr → Bool
  | .regular _ _ (.jcc _ _) | .regular _ _ .ret
  | .regular _ _ (.jmp (.rel (.sub (.label _) .after_current_instruction)))
  | .regular _ _ (.call (.rel (.sub (.label _) .after_current_instruction))) => true
  | .regular _ _ op => okOp F op
  | _ => false

def isCall : Instr → Bool
  | .regular _ _ (.call _) => true
  | _ => false

def isRet : Instr → Bool
  | .regular _ _ .ret => true
  | _ => false

/-! ## What the forms give -/

section
variable {L₁ L₂ : Labels} {p₁ p₂ : Std.Rco Int64} {F : Kraken.Label → Bool} {w : Width}

theorem sub_shift (l u : Int64) : ∃ k : Int, (l - u).toInt = l.toInt - u.toInt + 2 ^ 64 * k := by
  have h := Int.bmod_add_bdiv (l.toInt - u.toInt) (2 ^ 64)
  rw [Int64.toInt_sub]
  exact ⟨-(l.toInt - u.toInt).bdiv (2 ^ 64), by omega⟩

/-- `label(%rip)` is the address of the label wherever the instruction is. -/
theorem rip_disp (w : Width) (l u u' : Int64) (i : Int) :
    BitVec.ofInt w.bits (u.toInt + i + (l - u).toInt) = BitVec.ofInt w.bits (u'.toInt + i + (l - u').toInt) := by
  obtain ⟨k, hk⟩ := sub_shift l u
  obtain ⟨k', hk'⟩ := sub_shift l u'
  rw [hk, hk']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  congr 1
  cases w <;> simp only [Width.bits, Nat.reducePow, Nat.reduceMul, Int.reducePow] <;> omega

theorem same_addr {a : AddrExpr} (h : okAddr F a = true)
    (hF : ∀ l ∈ a.usedLabels, F l = true → @label! L₁ l = @label! L₂ l) : SameAddr L₁ L₂ p₁ p₂ a := by
  intro z s
  obtain ⟨base, idx, disp⟩ := a
  unfold okAddr at h
  split at h <;> rename_i hb hd <;> first | (exact (Bool.false_ne_true h).elim) | skip
  all_goals
    dsimp only at hb hd
    subst hb hd
  case h_2 | h_3 => rfl
  rename_i l
  have e := hF l (by simp [AddrExpr.usedLabels, ConstExpr.usedLabels]) h
  simp only [AddrExpr.interp, ConstExpr.interp!, e]
  exact rip_disp _ _ _ _ _

theorem same_rm {o : RegOrMem w} (h : okRM F o = true)
    (hF : ∀ l ∈ o.usedLabels, F l = true → @label! L₁ l = @label! L₂ l) : SameRM L₁ L₂ p₁ p₂ o := by
  cases o with
  | reg _ => trivial
  | mem a => exact same_addr h hF

theorem same_operand {o : Operand w} (h : okOperand F o = true)
    (hF : ∀ l ∈ o.usedLabels, F l = true → @label! L₁ l = @label! L₂ l) : SameOperand L₁ L₂ p₁ p₂ o := by
  cases o with
  | regOrMem m => exact same_rm h hF
  | imm c => cases c <;> first | rfl | exact (Bool.false_ne_true h).elim

theorem same_count {c : ShiftCountExpr} (h : okCount c = true) : SameCount L₁ L₂ p₁ p₂ c := by
  cases c with
  | cl => trivial
  | imm8 c => cases c <;> first | rfl | exact (Bool.false_ne_true h).elim

theorem same_op {op : Operation w} (h : okOp F op = true)
    (hF : ∀ l ∈ op.usedLabels, F l = true → @label! L₁ l = @label! L₂ l) : SameOp L₁ L₂ p₁ p₂ op := by
  cases op <;> try exact (Bool.false_ne_true h).elim
  case bswap => trivial
  case imul d s t =>
    simp only [okOp, Bool.and_eq_true] at h
    refine ⟨fun d' hd => ?_, same_rm h.1.2 fun l hl => hF l ?_, same_operand h.2 fun l hl => hF l ?_⟩
    · cases hd
      exact same_rm h.1.1 fun l hl => hF l (by simp [Operation.usedLabels, hl])
    · simp [Operation.usedLabels, hl]
    · simp [Operation.usedLabels, hl]
  case shl d c | shr d c | sar d c =>
    simp only [okOp, Bool.and_eq_true] at h
    exact ⟨same_rm h.1 fun l hl => hF l (by simp [Operation.usedLabels, hl]), same_count h.2⟩
  case lea d a => exact same_addr h hF
  case prefetch d a => exact same_addr h hF
  case push s => exact same_operand h hF
  all_goals first
    | exact same_rm h hF
    | (simp only [okOp, Bool.and_eq_true] at h
       exact ⟨same_rm h.1 fun l hl => hF l (by simp [Operation.usedLabels, hl]),
        same_operand h.2 fun l hl => hF l (by simp [Operation.usedLabels, hl])⟩)
    | (simp only [okOp, Bool.and_eq_true] at h
       exact ⟨same_rm h.1 fun l hl => hF l (by simp [Operation.usedLabels, hl]),
        same_rm h.2 fun l hl => hF l (by simp [Operation.usedLabels, hl])⟩)

end

/-! ## One instruction -/

section
variable {L₁ L₂ : Labels} {g : Int64 → Int64} {a b : Int64} {F : Kraken.Label → Bool} {Rd Wr : Nat → Prop}
  {Q : MachineState → Prop}

theorem rel_target (b l : Int64) : Int64.ofBitVec (b + (l - b)).toBitVec = l := by
  rw [Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel]

/-- **What holds after an instruction that is no `ret` in the second layout holds, moved, in the first.** -/
theorem moves {i : Instr} (ok : okInstr F i = true) (hl : ∀ l ∈ i.usedLabels, @label! L₂ l = g (@label! L₁ l))
    (hF : ∀ l ∈ i.usedLabels, F l = true → g (@label! L₁ l) = @label! L₁ l) (hc : isCall i = true → g b = b)
    (hr : isRet i = false) (s : MachineData)
    (h : AllS Rd Wr Q (@Instr.interp L₂ i s ⟨g a, g b⟩ (fun s => .done ⟨s, g b⟩) fun a s => .done ⟨s, a⟩)) :
    AllS Rd Wr (fun m => Q ⟨m.data, g m.pc⟩)
      (@Instr.interp L₁ i s ⟨a, b⟩ (fun s => .done ⟨s, b⟩) fun a s => .done ⟨s, a⟩) := by
  cases i with
  | avx _ _ _ => exact nomatch ok
  | regular z w op =>
    unfold okInstr at ok
    split at ok <;> rename_i heq <;> try cases heq
    · -- a conditional jump
      rename_i cc l
      have e := hl l (by simp [Instr.usedLabels, Operation.usedLabels])
      simp only [Instr.interp, Operation.interp, require_exec_access, AllS] at h ⊢
      split at h <;> rename_i t
      · rw [if_pos t]; rw [e] at h; exact h
      · rw [if_neg t]; exact h
    · exact nomatch hr
    · -- a jump
      rename_i l
      have e := hl l (by simp [Instr.usedLabels, Operation.usedLabels, RelRegOrMem.usedLabels, ConstExpr.usedLabels])
      simp only [Instr.interp, Operation.interp, require_exec_access, AllS, RelRegOrMem.interp, ConstExpr.interp!,
        rel_target] at h ⊢
      rw [e] at h
      exact h
    · -- a call
      rename_i l
      have e := hl l (by simp [Instr.usedLabels, Operation.usedLabels, RelRegOrMem.usedLabels, ConstExpr.usedLabels])
      have e' := hc rfl
      simp only [Instr.interp, Operation.interp, require_exec_access, AllS, RelRegOrMem.interp, ConstExpr.interp!,
        rel_target] at h ⊢
      rw [e'] at h
      refine gives_store (Q := Q) (fun s => ?_) h
      intro t
      rw [e] at t
      exact t
    rotate_left
    · exact (Bool.false_ne_true ok).elim
    · -- all others
      have same : SameOp L₁ L₂ ⟨a, b⟩ ⟨g a, g b⟩ op := same_op ok fun l hm hf =>
        (hF l (by simpa [Instr.usedLabels] using hm) hf).symm.trans (hl l (by simpa [Instr.usedLabels] using hm)).symm
      simp only [Instr.interp, require_exec_access, AllS] at h ⊢
      rw [← same.interp (z := ⟨z⟩) (jmp := fun a s => .done ⟨s, a⟩)] at h
      letI := L₁
      letI : AddressSize := ⟨z⟩
      exact gives_op (Q := Q) (next' := fun s => .done ⟨s, g b⟩) op (goesOn_of_same same) s (fun s t => t) h

/-- **A `ret` does the same in both layouts.** -/
theorem moves_ret {i : Instr} (hr : isRet i = true) {p₁ p₂ : Std.Rco Int64} (s : MachineData)
    {next next' : MachineData → Effects}
    (h : AllS Rd Wr Q (@Instr.interp L₂ i s p₂ next' fun a s => .done ⟨s, a⟩)) :
    AllS Rd Wr Q (@Instr.interp L₁ i s p₁ next fun a s => .done ⟨s, a⟩) := by
  unfold isRet at hr
  split at hr
  · exact h
  · exact nomatch hr

end

end Agree.Along
