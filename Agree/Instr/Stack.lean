module

public import Agree.Instr.Moves
public import X86Demo.Proofs.Instructions

/-!
# The stack

PUSH stores below the stack pointer and then moves it. Kraken's model moves it first; nothing can
tell the difference.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem Operand Operation Reg64)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData}
  {post : Kraken.MachineState MachineData → Prop}

section
variable [Labels]

/-- The stack pointer moves by `d`. -/
theorem Held.moveStack (h : Held s W p r₀ x₀ k r x) {d v : BitVec 64}
    (e : k.regs.get64 .rsp + d = v) {Q : Unit → Regs → InstrState → Prop}
    (K : ∀ r', Held s W p r₀ x₀ { k with regs := k.regs.set64 .rsp v } r' x → Q () r' x) :
    s.Runs (Sem.moveStack d) r x Q := by
  refine .done (WpEnv.moveStack h.ord) (K _ (h.setGprs fun b => ?_))
  have rsp : r.gpr.get .rsp = k.regs.get64 .rsp := h.rel.gpr .rsp
  rw [Table.get_set, get_set64, rsp, e, ← h.rel.gpr b]
  by_cases eq : b = .rsp
  · subst eq; simp [gpr]
  · rw [ite_eq_right eq, ite_eq_right fun e => eq (gpr_injective _ _ (by simpa [gpr] using e))]
    rfl

/-- A slot of the stack, `d` bytes above the stack pointer. -/
theorem At.slot (h : At s late W p r₀ x₀ k r x) {d addr : BitVec 64} {kind : AccessKind}
    (e : k.regs.get64 .rsp + d = addr) (shadow : kind = .read ∨ kind = .write)
    (use : Usable s.space kind addr.toNat 8) {Q : Loc → Regs → InstrState → Prop}
    (K : ∀ loc y, Located s.space kind addr.toNat 8 loc → At s late W p r₀ x₀ k r y →
      Q loc r y) :
    s.Runs (Sem.stackOffset d) r x fun o r y => s.Runs (Sem.locate .ss o 8 kind) r y Q := by
  refine (.done (WpEnv.stackOffset h.ord) ?_)
  rw [show r.gpr.get .rsp + d = addr by rw [show r.gpr.get .rsp = _ from h.rel.gpr .rsp, e]]
  exact runs_locate h.ord h.setting.plain h.setting.again (unbased (.inl rfl)) shadow use (by decide)
    (by decide) fun loc y found saved mem => K loc y found (h.same saved mem)

/-- Kraken's model moves the stack pointer and then stores. -/
theorem At.push (h : At s late W p r₀ x₀ k r x) {v sp : BitVec 64} {ret : MachineData → Effects}
    (e : k.regs.get64 .rsp - 8#64 = sp)
    (a : Allows W post (MachineData.store { k with regs := k.regs.set64 .rsp sp } sp (w := .W64) v ret))
    {Q : Unit → Regs → InstrState → Prop}
    (K : ∀ k' r' y, Held s W p r₀ x₀ k' r' y → Allows W post (ret k') → Q () r' y) :
    s.Runs (Sem.pushValue (n := 64) v) r x Q := by
  have e : k.regs.get64 .rsp + -8#64 = sp := by rw [← e, BitVec.sub_eq_add_neg]
  have ⟨⟨v', here⟩, own, a⟩ := Allows.store a
  have here : Value k.dmem sp .W64 v' := here
  have own := own_of h.rel.mem here own
  refine .bind (.bind (h.slot e (.inr rfl) (h.rel.mem.usable_write here own) fun loc y found h => ?_))
  refine .bind (h.storeLoc (v := v) here own found fun z h => ?_)
  exact h.moveStack e fun r' h => K _ r' z h a

theorem At.pop (h : At s late W p r₀ x₀ k r x) {ret : BitVec 64 → MachineData → Effects}
    (a : Allows W post (k.load (k.regs.get64 .rsp) .W64 ret))
    {Q : BitVec 64 → Regs → InstrState → Prop}
    (K : ∀ v r' y, Value k.dmem (k.regs.get64 .rsp) .W64 v →
      Held s W p r₀ x₀ { k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp + 8#64) } r' y →
      Allows W post (ret v k) → Q v r' y) :
    s.Runs (Sem.popValue 64) r x Q := by
  have ⟨v, here, a⟩ := Allows.load a
  refine .bind (.mono (h.slot (BitVec.add_zero _) (.inl rfl) (h.rel.mem.usable_read here)
    fun loc y found h => ?_) fun _ _ _ => .bind)
  refine .bind ?_
  refine h.loadLoc here (fun i lt => found.get lt) found.length fun z h _ => ?_
  exact .bind (h.moveStack rfl fun r' h => .done rfl (K v r' z here h a))

/-! ## PUSH and POP -/

def pushSource (p : Std.Rco Int64) : Operand .W64 → RegMemImm .b64
  | .regOrMem (.reg g) => .reg (reg g)
  | .regOrMem (.mem e) => .mem (address p e)
  | .imm v => .imm (constant p .W64 v)

theorem covers_push {o : Operand .W64} (ok : FineSource o) :
    Covers p (.push o) (.stack (.push .b64 (pushSource p o))) := by
  intro s late W post k r x h _ a
  replace a : Allows W post (o.interp k p fun v k => MachineData.store
    { k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp - 8#64) } (k.regs.get64 .rsp - 8#64)
    (w := .W64) v fun data => .done ⟨data, p.upper⟩) := a
  refine .bind (.done rfl (.bind ?_))
  have push {v : BitVec 64} {y : InstrState} (h : At s late W p r x k r y)
      (a : Allows W post (MachineData.store
        { k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp - 8#64) } (k.regs.get64 .rsp - 8#64)
        (w := .W64) v fun data => .done ⟨data, p.upper⟩)) :
      s.Runs (Sem.pushValue (n := 64) v) r y fun _ r' y => Ends s W post r x r' y :=
    h.push rfl a fun k' r' z h a => h.ends a
  cases o with
  | imm v =>
    have a : Allows W post (MachineData.store
        { k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp - 8#64) } (k.regs.get64 .rsp - 8#64)
        (w := .W64) (constant p .W64 v) fun data => .done ⟨data, p.upper⟩) := a
    generalize e : constant p .W64 v = u at a
    refine .done (a := u) (r' := r) ?_ (push h a)
    rw [← e]
    rfl
  | regOrMem o =>
    cases o with
    | reg g =>
      refine h.readReg g ?_
      have a : Allows W post (MachineData.store
          { k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp - 8#64) } (k.regs.get64 .rsp - 8#64)
          (w := .W64) (k.regs.get g) fun data => .done ⟨data, p.upper⟩) := a
      generalize k.regs.get g = u at a
      exact push h a
    | mem e =>
      have a : Allows W post (k.load ((e.interp k.regs p).zeroExtend 64) .W64 fun v k =>
        MachineData.store { k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp - 8#64) }
          (k.regs.get64 .rsp - 8#64) (w := .W64) v fun data => .done ⟨data, p.upper⟩) := a
      refine h.readMem ok a fun v y h a => ?_
      exact push (v := v) h a

theorem covers_pop {g : Reg64} :
    Covers p (.pop (.reg (.low g .W64))) (.stack (.pop .b64 (.reg (.low (gpr g))))) := by
  intro s late W post k r x h _ a
  replace a : Allows W post (k.load (k.regs.get64 .rsp) .W64 fun v k => .done
    ⟨{ k with regs := (k.regs.set64 .rsp (k.regs.get64 .rsp + 8#64)).set (.low g .W64) v },
      p.upper⟩) := a
  refine .bind (.done rfl (.bind (h.pop a fun v r' y _ h a => ?_)))
  exact h.writeReg (.low g .W64) v fun r' h => h.ends a

end
end Agree
