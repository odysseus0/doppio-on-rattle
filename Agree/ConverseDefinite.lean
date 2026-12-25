module

public import Agree.Converse

/-!
# Instructions for which Kraken's model leaves one outcome open

These are all of Doppio's instructions but logic, shifts, `bsr`, `mul`, `imul` and `div`. The models then allow the
same outcomes on every processor: `covers_operation` is one direction, and `attains_definite` the other.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation)

variable {W : BitVec 64 → Prop} {p : Std.Rco Int64} {k : MachineData} {w : Width}
  {m : Kraken.MachineState MachineData}

/-! ## Reading and writing operands -/

section
variable [Labels]

/-- What an access to memory leaves open is what goes on after it, or nothing. -/
theorem load_known (addr : BitVec 64) (w : Width) (k : MachineData) :
    (∃ v, ∀ ret : w.type → MachineData → Effects,
      (∀ W post, Allows W post (k.load addr w ret) ↔ Allows W post (ret v k)) ∧
      ∀ m, Leaves (k.load addr w ret) m ↔ Leaves (ret v k) m) ∨
    ∀ (ret : w.type → MachineData → Effects) W post m,
      ¬ Allows W post (k.load addr w ret) ∧ ¬ Leaves (k.load addr w ret) m := by
  cases e : Mem.loadInt k.dmem addr w.bytes with
  | some i =>
    refine .inl ⟨.ofInt _ i, fun ret => ?_⟩
    unfold MachineData.load Kraken.require_access
    dsimp only
    split <;> simp only [Allows, Leaves, e, implies_true, and_self]
  | none =>
    refine .inr fun ret W post m => ?_
    unfold MachineData.load Kraken.require_access
    dsimp only
    split <;> simp [Allows, Leaves, e]

theorem interp_known (o : RegOrMem w) (k : MachineData) (p : Std.Rco Int64) :
    (∃ v, ∀ ret : w.type → MachineData → Effects,
      (∀ W post, Allows W post (o.interp k p ret) ↔ Allows W post (ret v k)) ∧
      ∀ m, Leaves (o.interp k p ret) m ↔ Leaves (ret v k) m) ∨
    ∀ (ret : w.type → MachineData → Effects) W post m,
      ¬ Allows W post (o.interp k p ret) ∧ ¬ Leaves (o.interp k p ret) m := by
  cases o with
  | reg g => exact .inl ⟨k.regs.get g, fun ret => ⟨fun _ _ => .rfl, fun _ => .rfl⟩⟩
  | mem e => exact load_known _ w k

theorem source_known (o : Operand w) (k : MachineData) (p : Std.Rco Int64) :
    (∃ v, ∀ ret : w.type → MachineData → Effects,
      (∀ W post, Allows W post (o.interp k p ret) ↔ Allows W post (ret v k)) ∧
      ∀ m, Leaves (o.interp k p ret) m ↔ Leaves (ret v k) m) ∨
    ∀ (ret : w.type → MachineData → Effects) W post m,
      ¬ Allows W post (o.interp k p ret) ∧ ¬ Leaves (o.interp k p ret) m := by
  cases o with
  | regOrMem o => exact interp_known o k p
  | imm v => exact .inl ⟨constant p w v, fun ret => ⟨fun _ _ => .rfl, fun _ => .rfl⟩⟩

theorem Single.load {addr : BitVec 64} {ret : w.type → MachineData → Effects}
    (one : ∀ v, Single (ret v k)) : Single (k.load addr w ret) := by
  intro m m' h h'
  rcases load_known addr w k with ⟨v, same⟩ | none
  · rw [(same ret).2] at h h'
    exact one v m m' h h'
  · exact ((none ret (fun _ => True) (fun _ => True) m).2 h).elim

theorem Single.interp {o : RegOrMem w} {ret : w.type → MachineData → Effects}
    (one : ∀ v, Single (ret v k)) : Single (o.interp k p ret) := by
  cases o with
  | reg g => exact one _
  | mem e => exact .load one

theorem Single.source {o : Operand w} {ret : w.type → MachineData → Effects}
    (one : ∀ v, Single (ret v k)) : Single (o.interp k p ret) := by
  cases o with
  | regOrMem o => exact .interp one
  | imm v => exact one _

theorem Single.store {addr : BitVec 64} {v : w.type} {ret : MachineData → Effects}
    (one : ∀ k, Single (ret k)) : Single (k.store addr v ret) := by
  intro m m' h h'
  unfold MachineData.store Kraken.require_access at h h'
  dsimp only at h h'
  cases e : Mem.loadInt k.dmem addr w.bytes with
  | some i => split at h <;> rename_i c <;> simp only [Leaves, e, c, ↓reduceDIte] at h h' <;> exact one _ m m' h h'
  | none => split at h <;> simp only [Leaves, e] at h

theorem Single.set {d : RegOrMem w} {v : w.type} {ret : MachineData → Effects}
    (one : ∀ k, Single (ret k)) : Single (k.set d v p ret) := by
  cases d with
  | reg g => exact one _
  | mem e => exact .store one

/-! ## The instructions -/

/-- Kraken's model leaves no choice in these. -/
def definite : {w : Width} → Operation w → Bool
  | _, .mov .. | _, .movzx .. | _, .movsx .. | _, .lea .. | _, .setcc .. | _, .cmovcc .. => true
  | _, .add .. | _, .sub .. | _, .adc .. | _, .sbb .. | _, .cmp .. => true
  | _, .inc _ | _, .dec _ | _, .neg _ | _, .not _ => true
  | .W32, .bswap _ | .W64, .bswap _ | _, .xchg (.reg _) _ => true
  | _, .push _ | _, .pop _ | _, .jmp (.rel _) | _, .jcc .. | _, .call (.rel _) | _, .ret => true
  | _, .nop | _, .prefetch .. => true
  | _, _ => false

theorem definite_single {op : Operation w} (d : definite op = true) :
    Single (outcomes op p k) := by
  cases op <;> dsimp only [outcomes, Operation.interp]
  case mov => refine .source fun _ => ?_; exact .set fun _ => .done
  case movzx | movsx => refine .interp fun _ => ?_; exact .set fun _ => .done
  case add | sub | adc | sbb =>
    refine .source fun _ => ?_
    refine .interp fun _ => ?_
    exact .set fun _ => .done
  case inc | dec | neg | not => refine .interp fun _ => ?_; exact .set fun _ => .done
  case cmp => refine .interp fun _ => ?_; refine .source fun _ => ?_; exact .done
  case setcc => exact .set fun _ => .done
  case cmovcc => refine .interp fun _ => ?_; exact .done
  case push => refine .source fun _ => ?_; exact .store fun _ => .done
  case pop => refine .load fun _ => ?_; exact .set fun _ => .done
  case ret => refine .load fun _ => ?_; exact .done
  case lea | nop | prefetch => exact .done
  case bswap => cases w <;> first | exact .done | cases d
  case xchg o _ => cases o <;> first | exact .done | cases d
  case jmp t => cases t <;> first | exact .done | cases d
  case call t =>
    cases t with
    | rel c => dsimp only [Kraken.X64.RelRegOrMem.interp]; exact .store fun _ => .done
    | _ => cases d
  case jcc cc l =>
    show Single (if cc.interp k.status then .done _ else .done _)
    split <;> exact .done
  all_goals cases d

/-- **The converse for the instructions that leave nothing open.** On every processor, and with operands in
registers and in memory, Rattle's model allows the outcome that Kraken's model gives. `Decode.operation` writes
the instruction in Rattle's syntax. `ret` needs a return address below 2^47: Kraken's model also returns to an
address that is not canonical, where the processor faults (`ret_differs`). -/
theorem attains_definite {on : WpEnv → Prop} {op : Operation w} {i : Instr}
    (t : letI := Doppio.noLabels; Decode.operation op = some i)
    (a : acceptsOperation p.upper op = true) (d : definite op = true) :
    letI := Doppio.noLabels; Attains on (Fits p op) p op i :=
  letI := Doppio.noLabels
  (covers_operation t a).attains fun _ => definite_single d

/-- The same for a conditional jump, which Doppio's decoder reads on its own. -/
theorem attains_jcc {on : WpEnv → Prop} {cc : Kraken.X64.CondCode} {l : Kraken.X64.Label}
    (low : Low (Kraken.label! l).toBitVec) :
    Attains on (fun _ => True) p (w := w) (.jcc cc l) (.branch (.jcc (cond cc) .b64 (distance p l))) :=
  ((covers_jcc low).when _).attains fun _ => definite_single rfl

end
end Agree
