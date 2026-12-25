module

public import Agree.Stack

/-!
# Jumps, calls and returns

Kraken's model jumps to any address. The processor faults if the target is not canonical, so each
rule here asks for a target in the lower half of the address space, where all user code is.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RelRegOrMem ConstExpr CondCode Operation Reg64)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop}

/-- An address that user code may jump to. -/
def Low (target : BitVec 64) : Prop := target.toNat < 2 ^ 47

theorem noShadow {h : UserConfig} (o : Ordinary h r) : r.shadowActive = false := by
  have : r.shadowEnabled = false := by
    rw [Regs.shadowEnabled, o.enforcement]
    simp [CetControl.ofBits, Bits.bit]
  simp [Regs.shadowActive, this]

theorem checked_target {env : Env} (h : Held s W p r₀ x₀ k r x) {target : BitVec 64}
    (low : Low target) : Sem.checkTarget target env r = .ret ((), r) :=
  bind_done (h.ord.linearCode (canonical_low low)) rfl

theorem Held.jumps (h : Held s W p r₀ x₀ k r x) {target : BitVec 64} (low : Low target)
    {Q : Unit → Regs → InstrState → Prop} (K : Q () { r with rip := target } x) :
    s.Runs (Sem.jump target) r x Q := by
  refine .bind (.done (checked_target h low) (.bind ?_))
  exact ⟨trivial, .done rfl K⟩

/-- The jump is the last step of the instruction. -/
theorem Held.jump (h : Held s W p r₀ x₀ k r x) {target : BitVec 64} (low : Low target)
    (a : post ⟨k, .ofBitVec target⟩) :
    s.Runs (Sem.jump target) r x fun _ r' y => Ends s W post r₀ x₀ r' y := by
  refine h.jumps low ⟨h.saved, ?_, k, _, a, ⟨h.rel.gpr, h.rel.flags, h.rel.mem⟩, rfl⟩
  rw [h.only]
  rfl

theorem same_width (v : BitVec 64) : Bits.zext 64 v = v := BitVec.setWidth_eq v

/-- A relative target, as the two models compute it. -/
theorem Held.relative (h : Held s W p r₀ x₀ k r x) {offset : BitVec 64} {target : BitVec 64}
    (e : p.upper.toBitVec + offset = target) {env : Env} :
    relativeTarget .b64 offset env r = .ret (target, r) := by
  show Prog.ret (Bits.zext 64 (r.rip + offset), r) = _
  rw [same_width, h.rip, e]

theorem Held.jumpTo (h : Held s W p r₀ x₀ k r x) {target : BitVec 64} (low : Low target)
    (a : post ⟨k, .ofBitVec target⟩) :
    s.Runs (Insn.jumpTo .b64 target) r x fun _ r' y => Ends s W post r₀ x₀ r' y := by
  show s.Runs (Sem.jump (Bits.zext 64 target)) r x _
  rw [same_width]
  exact h.jump low a

theorem checked_early (h : Held s W p r₀ x₀ k r x) {target : BitVec 64} (low : Low target)
    {first : Sem Unit} :
    Sem.beforeFault (Sem.checkTarget target) first s.env r = .ret ((), r) :=
  bind_done (attempt_done (a := ((), r)) (bind_done (checked_target h low) rfl)) rfl

section
variable [Labels]

/-- The distance to a label from the end of the instruction. -/
def distance (p : Std.Rco Int64) (l : Kraken.X64.Label) : BitVec 64 :=
  (Kraken.label! l - p.upper).toBitVec

theorem covers_jmp {c : ConstExpr} (low : Low (p.upper + c.interp! p).toBitVec) :
    Covers p (w := w) (.jmp (.rel c)) (.branch (.jmp .b64 (c.interp! p).toBitVec)) := by
  intro s late W post k r x h _ a
  exact .bind (.done rfl (.bind (.done (h.relative rfl) (h.jumpTo low a))))

theorem covers_jcc {cc : CondCode} {l : Kraken.X64.Label} (low : Low (Kraken.label! l).toBitVec) :
    Covers p (w := w) (.jcc cc l) (.branch (.jcc (cond cc) .b64 (distance p l))) := by
  intro s late W post k r x h _ a
  have a : Allows W post (if cc.interp k.status then .done ⟨k, Kraken.label! l⟩
    else .done ⟨k, p.upper⟩) := a
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl ?_)))))
  rw [h.cond]
  cases c : cc.interp k.status with
  | false => rw [c] at a; exact .done rfl (h.ends a)
  | true =>
    rw [c] at a
    have e : p.upper.toBitVec + distance p l = (Kraken.label! l).toBitVec := by
      show p.upper.toBitVec + ((Kraken.label! l).toBitVec - p.upper.toBitVec) = _
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    refine .bind (.done (when_false (by rw [h.ord.long]; rfl)) (.bind (.done (h.relative e) ?_)))
    exact h.jumpTo low a

/-- Rattle's model lets the target be checked before the push or after it. Both checks pass. The
shadow stack is off. -/
theorem At.callTo (h : At s late W p r₀ x₀ k r x) {target : BitVec 64} (low : Low target)
    {shadowed : Bool} (a : Allows W post (MachineData.store
      { k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp - 8#64) } (k.regs.get64 .rsp - 8#64)
      (w := .W64) p.upper.toBitVec fun data => .done ⟨data, .ofBitVec target⟩)) :
    s.Runs (Insn.callTo .b64 target shadowed) r x fun _ r' y => Ends s W post r₀ x₀ r' y := by
  unfold Insn.callTo
  rw [show Bits.zext 64 target = target from same_width target]
  have rest : s.Runs (Sem.pushValue (n := 64) p.upper.toBitVec) r x fun _ r' y =>
      s.Runs (do
        Insn.popAtFault .b64 (Sem.checkTarget target)
        Insn.jumpTo .b64 target) r' y fun _ r' y => Ends s W post r₀ x₀ r' y := by
    refine h.push rfl a fun k' r' z h a => ?_
    refine .bind (.bind (.done rfl (.done (when_false ?_) (h.jumpTo low a))))
    rw [noShadow h.ord]; rfl
  refine .bind (.bind (.done rfl ?_))
  rw [noShadow h.ord, Bool.and_false]
  refine .bind (.bind (Runs.shows fun b => .when (fun _ => ?_) fun _ => ?_))
  · refine .done (checked_early h.toHeld low) ?_
    show s.Runs (Sem.pushValue (n := 64) (Bits.zext 64 r.rip)) r x _
    rw [same_width, h.rip]
    exact rest
  · show s.Runs (Sem.pushValue (n := 64) (Bits.zext 64 r.rip)) r x _
    rw [same_width, h.rip]
    exact rest

theorem covers_call {c : ConstExpr} (low : Low (p.upper + c.interp! p).toBitVec) :
    Covers p (w := w) (.call (.rel c)) (.branch (.call .b64 (c.interp! p).toBitVec)) := by
  intro s late W post k r x h _ a
  exact .bind (.done rfl (.bind (.done (h.relative rfl) (h.callTo low a))))

/-- The return address on the stack is one that user code may jump to. -/
def ReturnsLow (k : MachineData) : Prop :=
  ∀ v, Value k.dmem (k.regs.get64 .rsp) .W64 v → Low v

theorem covers_ret : CoversWhen ReturnsLow p (w := w) .ret (.branch (.ret .b64 0#16)) := by
  intro s late W post k r x low h _ a
  replace a : Allows W post (k.load (k.regs.get64 .rsp) .W64 fun v k =>
    .done ⟨{ k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp + 8#64) }, .ofBitVec v⟩) := a
  refine .bind (.done rfl (.bind (.bind (.done rfl ?_))))
  rw [noShadow h.ord]
  refine h.pop a fun v r' y here h a => .bind ?_
  show s.Runs (Sem.jump (Bits.zext 64 v)) r' y _
  rw [same_width]
  refine h.jumps (low v here) ?_
  refine .done (WpEnv.moveStack (h.ord.setRip _)) ⟨h.saved, ?_, _, _, a,
    ⟨fun b => ?_, h.rel.flags, h.rel.mem⟩, rfl⟩
  · rw [h.only]; rfl
  · refine .trans ?_ (h.rel.gpr b)
    show (r'.gpr.set .rsp (r'.gpr.get .rsp + 0#64)).get (gpr b) = r'.gpr.get (gpr b)
    rw [BitVec.add_zero, Table.get_set]
    split
    · rename_i e; rw [eq_of_beq e]
    · rfl

/-! ## No effect -/

theorem covers_nop : Covers p (w := w) .nop (.move .nop) := by
  intro s late W post k r x h _ a
  exact .bind (.done rfl (.done rfl (h.ends a)))

def hint : Kraken.X64.PrefetchLevel → PrefetchHint
  | .t0 => .t0 | .t1 => .t1 | .t2 => .t2 | .nta => .nta

/-- A prefetch never faults, whatever its address. -/
theorem covers_prefetch {l : Kraken.X64.PrefetchLevel} {e : Kraken.X64.AddrExpr} :
    Covers p (w := w) (.prefetch l e) (.cache (.prefetch (hint l) (address p e))) := by
  intro s late W post k r x h _ a
  cases l <;> exact .bind (.done rfl (.done rfl (h.ends a)))

end
end Agree
