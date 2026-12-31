module

public import Agree.Converse.Products
public import Agree.Instr.ScanWitness

/-!
# Where Kraken's model allows more

* `bsr` on an Intel processor: Kraken's model lets CF, PF, AF, SF and OF take any values. Intel's manual, as
  Rattle's model reads it, clears CF, AF, SF and OF, or leaves all flags but ZF as they were.
* An undefined flag on a processor that Rattle's model lists by name: there the flag is the processor's own
  function of the operands and the old flags, so one of the two values that Kraken's model allows does not occur.
* `ret` to an address that is not canonical: Kraken's model goes there, and the processor faults.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x y : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop} {m : Kraken.MachineState MachineData} {n : Nat}

/-- What is proved of every outcome holds of one that may happen. -/
theorem Can.runs {α : Type} {c : Sem α} {Q Q' : α → Regs → InstrState → Prop} (h : Can s c r x Q)
    (w : s.Runs c r x Q') : ∃ a r' y, Q a r' y ∧ Q' a r' y :=
  have ⟨a, r', y, path, _, q⟩ := h
  ⟨a, r', y, q, path.wp w⟩

section
variable [Labels]

/-! ## BSR on Intel's processors -/

/-- On an Intel processor a scan keeps CF, or clears it. -/
theorem scan_carry (intel : s.env.cpu.vendor = .intel) {u : ChipResult} {v : Bits n} (clear : r.flags.cf = false) :
    s.Runs (setScanFlags u v) r x fun _ r' _ => r'.flags.cf = false := by
  refine .bind (.done rfl (.bind (.done (a := false) (r' := { r with flags := r.flags.set (v.toNat == 0) .zf }) ?_ ?_)))
  · show Prog.ret (s.env.cpu.hasQuirk .scanFreesFlags, _) = _
    rw [CpuModel.hasQuirk, intel]
    rfl
  · refine .bind (Runs.shows fun keeps => ?_)
    cases keeps with
    | true => exact .done rfl clear
    | false =>
      refine .bind (.done rfl ?_)
      exact runs_undefine (r := { r with flags := _ }) fun f df same => (same .cf (by simp)).trans rfl

theorem index_flags {z : Size} {g : Gpr} {v : Bits z.bits} :
    s.Runs (writeIndex .high z g v) r x fun _ r' _ => r'.flags = r.flags := by
  refine .bind (.done rfl ?_)
  dsimp only
  split
  · refine .when (fun _ => .bind (Runs.shows fun b => .when (fun _ => .done rfl rfl) fun _ => rfl)) fun _ => rfl
  · exact .done rfl rfl

/-- **On every Intel processor Kraken's model allows more for `bsr`.** If CF is clear before, then Kraken's model
allows an outcome with CF set, and Rattle's does not. (So too for AF, SF and OF, which the proof leaves out.) -/
theorem bsr_looser_intel (intel : s.env.cpu.vendor = .intel) (h : At s late W p r x k r x)
    (clear : k.status.cf = false) {g g' : Kraken.X64.Reg w} {i : Instr} (t : bsrInstr p g (.reg g') = some i) :
    ∃ m, Leaves (outcomes (.bsr g (.reg g')) p k) m ∧
      ¬ Can s i.dispatch r x fun _ r' y => Ends s W (· = m) r x r' y := by
  refine ⟨_, ⟨(⟨true, false, false, false, false, false⟩ : StatusFlags), rfl⟩, fun can => ?_⟩
  have cf : r.flags.cf = false := by rw [show r.flags = _ from h.rel.flags]; exact clear
  have run : s.Runs i.dispatch r x fun _ r' _ => r'.flags.cf = false := by
    unfold bsrInstr at t
    split at t <;> cases t
    all_goals
      refine .bind (.done rfl (.bind (h.readReg g' ?_)))
      exact .bind (.mono index_flags fun _ r' y e => scan_carry intel (e ▸ cf))
  obtain ⟨_, r', y, ends, no⟩ := can.runs run
  obtain ⟨k', pc, same, rel, _⟩ := ends.outcome
  have yes : k'.status.cf = true := congrArg (fun m : Kraken.MachineState MachineData => m.data.status.cf) same
  exact Bool.noConfusion ((show r'.flags = _ from rel.flags) ▸ no |>.symm.trans yes)

/-! ## Undefined flags on processors that Rattle's model lists by name -/

/-- The processors never let the flag take any value: it is their own function of the inputs. -/
def Settled (s : WpEnv) (u : ChipResult) : Prop := (s.config.cfg.profile (.free u)).admits true = false

/-- The flags that Doppio's instructions leave undefined. -/
def doppioResults : List ChipResult := [.logic, .shl, .shr, .sar, .mul, .imul, .div, .bsr]

/-- Rattle's authors measured each processor that the model lists by name, and found its undefined flags settled. -/
theorem settled_of_measured {family : Chip} (exact' : s.config.cfg.Exact (.measured family)) {u : ChipResult}
    (one : u ∈ doppioResults) : Settled s u := by
  cases a : (s.config.cfg.profile (.free u)).admits true with
  | false => exact a
  | true =>
    exfalso
    obtain ⟨i, shows⟩ := exact'.least _ _ a
    have fits := exact'.valid.fits i
    simp only [CpuModel.fits, Bool.and_eq_true] at fits
    have chip := fits.1.1
    unfold CpuModel.profile Profile.seenOn at shows
    simp only [doppioResults, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases v : (s.config.cfg.cpu i).vendor <;> rw [v] at shows chip <;> revert shows chip <;>
      cases family <;> decide

/-- An undefined flag that is settled takes one value, which the state before the instruction fixes. -/
theorem undefine_settled {u : ChipResult} (settled : Settled s u) {operands : List (Bits n)} {g : Flag} :
    ∃ b, ∀ r x, s.Runs (Sem.undefine u operands [g]) r x fun _ r' _ => r'.flags.get g = b := by
  let own := (Flags.ofBits (s.env.cpu.result u 64
    (s.env.start.flags.toBits.toNat :: n :: operands.map Bits.toNat))).get g
  refine ⟨own, fun r x => .bind ⟨trivial, fun b ok => ?_⟩⟩
  cases b with
  | true => rw [settled] at ok; cases ok
  | false =>
    exact .done (Q := fun _ r' _ => r'.flags.get g = own) (a := ()) (r' := { r with flags := r.flags.set own g }) rfl
      (get_set ..)

/-- **On every processor that Rattle's model lists by name, Kraken's model allows more wherever a flag is
undefined.** Here for `test` of two registers: one of the two values of AF does not occur. -/
theorem test_looser_measured {family : Chip} (exact' : s.config.cfg.Exact (.measured family))
    (h : At s late W p r x k r x) {g g' : Kraken.X64.Reg w} :
    ∃ m, Leaves (outcomes (.test (.reg g) (.regOrMem (.reg g'))) p k) m ∧
      ¬ Can s (Instr.arithmetic (.test (size w) (.reg (reg g)) (.reg (reg g')))).dispatch r x
        fun _ r' y => Ends s W (· = m) r x r' y := by
  have ⟨b, own⟩ := undefine_settled (settled_of_measured exact' (.head _))
    (operands := [word (k.regs.get g) &&& word (k.regs.get g')]) (g := .af)
  refine ⟨_, ⟨!b, rfl⟩, fun can => ?_⟩
  have run : s.Runs (Instr.arithmetic (.test (size w) (.reg (reg g)) (.reg (reg g')))).dispatch r x
      fun _ r' _ => r'.flags.af = b := by
    refine .bind (.done rfl (.bind (h.readReg g (.bind (h.readReg g' ?_)))))
    exact .bind (.done rfl (own _ _))
  obtain ⟨_, r', y, ends, is⟩ := can.runs run
  obtain ⟨k', pc, same, rel, _⟩ := ends.outcome
  have other : k'.status.af = !b := congrArg (fun m : Kraken.MachineState MachineData => m.data.status.af) same
  rw [show r'.flags = _ from rel.flags] at is
  have is : k'.status.af = b := is
  rw [other] at is
  cases b <;> cases is

/-! ## A return to an address that is not canonical -/

/-- Code cannot go on at an address that is not canonical. -/
theorem linearCode_refused {env : Env} (o : Ordinary s.config r) {a : U64}
    (off : Segmentation.canonical r a = false) :
    ∃ e, Sem.linearAddress .cs a 1 .execute env r = .exit (.raise e) := by
  have found : Segmentation.linear r .cs a 1 .execute = Segmentation.refuse .cs := by
    simp [Segmentation.linear, o.mode, Segmentation.flat, Segmentation.start, o.long, o.width,
      wrap64, Segmentation.longModeBase, Segmentation.checked, Segmentation.canonicalRange,
      Segmentation.lastByte, off]
  refine ⟨Segmentation.fault .cs, ?_⟩
  show Prog.bind (Prog.bind (Segmentation.linear r .cs a 1 .execute) _) _ = _
  rw [found]
  rfl

/-- **Kraken's model returns to any address.** If the return address `v` on the stack is not canonical, then
Kraken's model leaves one outcome open, at `v`, and Rattle's model never completes the instruction: the processor
raises a general-protection fault. Doppio's runs never do this (`binary_safe_facts` in `Agree/Calls/Facts`). -/
theorem ret_differs (h : At s late W p r x k r x) {v : BitVec 64}
    (here : Value k.dmem (k.regs.get64 .rsp) .W64 v) (off : Segmentation.canonical r v = false)
    (says : Allows W (fun _ => True) (outcomes (w := w) .ret p k)) :
    (∃ m, Leaves (outcomes (w := w) .ret p k) m ∧ m.pc = .ofBitVec v) ∧
      ¬ Can s (Instr.branch (.ret .b64 0#16)).dispatch r x fun _ _ _ => True := by
  refine ⟨?_, fun ⟨a, r', y, path, _⟩ => ?_⟩
  · have a : Allows W (Leaves (outcomes (w := w) .ret p k)) (k.load (k.regs.get64 .rsp) .W64 fun v k =>
        .done ⟨{ k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp + 8#64) }, .ofBitVec v⟩) :=
      says.only fun m left => left
    obtain ⟨v', here', a⟩ := a.load
    exact ⟨_, a, by rw [here.unique here']⟩
  · let s' : WpEnv := { s with onFault := fun _ _ => True }
    have h' : At s' (fun _ => True) W p r x k r x := h.accepting fun _ _ _ => trivial
    have run : s'.Runs (Instr.branch (.ret .b64 0#16)).dispatch r x fun _ _ _ => False := by
      have a : Allows W (fun _ => True) (k.load (k.regs.get64 .rsp) .W64 fun v k =>
        .done ⟨{ k with regs := k.regs.set64 .rsp (k.regs.get64 .rsp + 8#64) }, .ofBitVec v⟩) := says
      refine .bind (.done rfl (.bind (.bind (.done rfl ?_))))
      rw [noShadow h'.ord]
      refine h'.pop a fun v' r' y here' h' _ => .bind ?_
      show s'.Runs (Sem.jump (Bits.zext 64 v')) r' y _
      rw [same_width, ← here.unique here']
      have off : Segmentation.canonical r' v = false := by rw [h'.only]; exact off
      obtain ⟨e, refused⟩ := linearCode_refused (env := s'.env) h'.ord off
      show s'.Wp (Prog.bind (Prog.bind (Sem.linearAddress .cs v 1 .execute s'.env r') _) _) y _
      rw [refused]
      exact trivial
    exact Path.wp (Path.other (s := s') (E := s.onFault) path) run

end
end Agree
