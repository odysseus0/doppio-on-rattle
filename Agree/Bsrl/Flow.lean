module

public import Agree.Bsrl.Check
public import Agree.Process.DoppioStep

/-!
# Where one step of the process can lead

For every operation of the decoder's table, a step ends at the next instruction, at the target written in the
instruction, or, for `ret`, at the address on the stack. `step_arrive` says it as Doppio's own `step` does: if the
sweep accepts an instruction that is no `ret`, every step from it ends at an address where control may arrive.
-/

open Kraken.X64 Doppio
open Doppio.Bytes hiding step
open ConLecheX86.Start (Proc)
open Agree (step_mono)

@[expose] public section
namespace Bsrl

/-- Every end of `e` satisfies `Q`, or `e` has a leaf at which no run goes on. -/
def Ends (Q : MachineState → Prop) (e : Effects) : Prop := e.All (fun _ => True) → e.All Q

section
variable {Q : MachineState → Prop}

theorem ends_done {m : MachineState} (h : Q m) : Ends Q (.done m) := fun _ => h

theorem ends_undefined {α : Type} [Kraken.NondetSupportingType α] {k : α → Effects} (h : ∀ v, Ends Q (k v)) :
    Ends Q (.undefined k) := fun t v => h v (t v)

theorem ends_load {s : MachineData} {a : BitVec 64} {w : Width} {k : w.type → MachineData → Effects}
    (h : ∀ v s, Ends Q (k v s)) : Ends Q (s.load a w k) := by
  unfold MachineData.load Ends
  rw [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_read_access]
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact id
  | some i => exact h _ _

theorem ends_store {s : MachineData} {a : BitVec 64} {w : Width} {v : w.type} {k : MachineData → Effects}
    (h : ∀ s, Ends Q (k s)) : Ends Q (s.store a v k) := by
  unfold MachineData.store Ends
  rw [Kraken.Effects.All_require_write_access, Kraken.Effects.All_require_write_access]
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact id
  | some i => exact h _

theorem ends_rmw {s : MachineData} {a : BitVec 64} {w : Width} {op : w.type → Option w.type}
    {k : w.type → MachineData → Effects} (h : ∀ v s, Ends Q (k v s)) : Ends Q (s.rmw a w op k) := by
  unfold MachineData.rmw Kraken.Effects.rmw Ends
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access]
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact id
  | some i =>
    dsimp only
    cases op (.ofInt _ i) with
    | none => exact h _ _
    | some _ => exact h _ _

variable [Kraken.Labels] [AddressSize] {p : Std.Rco Int64}

theorem ends_rm {w : Width} {o : RegOrMem w} {s : MachineData} {k : w.type → MachineData → Effects}
    (h : ∀ v s, Ends Q (k v s)) : Ends Q (o.interp s p k) := by
  cases o with
  | reg r => exact h _ _
  | mem a => exact ends_load h

theorem ends_operand {w : Width} {o : Operand w} {s : MachineData} {k : w.type → MachineData → Effects}
    (h : ∀ v s, Ends Q (k v s)) : Ends Q (o.interp s p k) := by
  cases o with
  | regOrMem m => exact ends_rm h
  | imm v => exact h _ _

theorem ends_set {w : Width} {d : Dst w} {s : MachineData} {v : w.type} {k : MachineData → Effects}
    (h : ∀ s, Ends Q (k s)) : Ends Q (s.set d v p k) := by
  cases d with
  | reg r => exact h _
  | mem a => exact ends_store h

omit [Kraken.Labels] [AddressSize] in
theorem ends_ite {c : Prop} [Decidable c] {a b : Effects} (ha : Ends Q a) (hb : Ends Q b) :
    Ends Q (if c then a else b) := by split <;> assumption

/-- **An operation of the table that is no jump, call or return ends where `next` ends.** -/
theorem ends_plain {w : Width} (op : Operation w) (hp : plain op = true) (s : MachineData)
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} (h : ∀ s, Ends Q (next s)) :
    Ends Q (op.interp p s next jmp) := by
  cases op <;> first | (exact Bool.noConfusion hp) | skip
  case xchg d r => cases d with
    | reg _ => exact h _
    | mem _ => simp only [Operation.interp]; exact ends_rmw fun _ _ => h _
  case bswap r => cases w <;> first | exact h _ | exact ends_undefined fun _ => h _
  all_goals
    simp only [Operation.interp]
    repeat' first
      | exact h _
      | exact fun t => t.elim
      | refine ends_load fun _ _ => ?_
      | refine ends_store fun _ => ?_
      | refine ends_operand fun _ _ => ?_
      | refine ends_rm fun _ _ => ?_
      | refine ends_set fun _ => ?_
      | refine ends_undefined fun _ => ?_
      | refine ends_ite ?_ ?_

end

/-- The address after a `call` is one at which control may arrive. -/
theorem arrive_after {z w : Width} {t : RelRegOrMem} {a : Nat} (ok : okAt (.instr (.regular z w (.call t))) a = true) :
    arriveN a = true := by
  rcases t with (_ | c | _ | _ | _) | _ | _ <;> first | exact (Bool.and_eq_true_iff.mp ok).1 | exact nomatch ok

/-- **Where a step can end, by the instruction**: the whole of what the sweep needs of the semantics. `a` is the
address after the instruction. -/
theorem step_arrive {f : File} {p : Proc} {d : Decoded} {a : Int64} (hf : f.fetch p.m.pc = some (d, a))
    (hd : ∀ (z w : Width), d ≠ .instr (.regular z w .ret)) (hok : okAt d a.toBitVec.toNat = true)
    (h0 : step f p fun _ => True) : step f p fun q => Arrive q.m.pc := by
  have hplus (c : Int64) : plus a.toBitVec.toNat c = (a + c).toBitVec.toNat := by
    rw [Int64.toBitVec_add, BitVec.toNat_add]; rfl
  unfold step at h0 ⊢
  rw [hf] at h0 ⊢
  match d with
  | .syscall =>
    obtain ⟨c, hc, hk⟩ := h0
    exact ⟨c, hc, Machine.kernel_mono (fun _ _ _ _ _ _ _ _ => hok) hk⟩
  | .jcc cc c =>
    simp only [okAt, Bool.and_eq_true, hplus] at hok
    dsimp only
    show Arrive (if _ then _ else _)
    split
    · exact hok.2
    · exact hok.1
  | .instr (.avx ..) => exact nomatch hok
  | .instr (.regular z w op) =>
    dsimp only at h0 ⊢
    letI := noLabels
    letI : AddressSize := ⟨z⟩
    have done1 (x : Int64) (hx : arriveN x.toBitVec.toNat = true) (s : MachineData) :
        Ends (fun m => Arrive m.pc) (.done ⟨s, x⟩) := ends_done hx
    by_cases hp : plain op = true
    · have ha : arriveN a.toBitVec.toNat = true := by
        cases op <;> first | (exact Bool.noConfusion hp) | (simp only [okAt, Bool.and_eq_true] at hok; exact hok.2)
      exact ends_plain op hp _ (done1 a ha) h0
    · cases op
      case ret => exact absurd rfl (hd z w)
      case jmp t =>
        rcases t with (_ | ⟨c⟩ | _ | _ | _) | _ | _
        case rel.int64 =>
          simp only [okAt, hplus] at hok
          exact hok
        all_goals exact nomatch hok
      case call t =>
        rcases t with (_ | ⟨c⟩ | _ | _ | _) | _ | _
        case rel.int64 =>
          simp only [okAt, Bool.and_eq_true, hplus] at hok
          exact ends_store (done1 _ hok.2) h0
        all_goals exact nomatch hok
      all_goals first
        | exact absurd rfl hp
        | (simp only [okAt, Bool.and_eq_true] at hok; exact absurd hok.1 hp)

end Bsrl
