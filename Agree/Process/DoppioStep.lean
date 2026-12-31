module

public import Doppio.Binary.ProcessRun
public import Doppio.Headline.Safety
public import Doppio.Start.Lift
public import Doppio.Start.Mem

/-!
# One step of Doppio's process

Doppio states its two headline theorems with `step`, one step of the process, and `stepSafe`, which also checks every
access to memory. Both say of a predicate `P` that it holds of every state in which the step can end. So the facts
here are those of a weakest precondition: `P` may be weakened, and two predicates that hold after a step hold
together.
-/

@[expose] public section
namespace Agree
open Kraken.X64
open Doppio (Exits stepSafe noLabels sysNumber)
open Doppio.Bytes (Decoded)
open ConLecheX86.Start (Proc OsCall Input CStr ChangedIn HasAt kernel)
open ConLecheX86.Check (V2.AllP)

/-! ## The kernel's part -/

theorem sysNumber_inj : ∀ {c c' : OsCall}, sysNumber c = sysNumber c' → c = c' := by
  intro c c' h
  cases c <;> cases c' <;> first | rfl | exact absurd h (by decide)

/-- What holds in each of several views of a system call's outcomes holds in all of them at once. -/
theorem kernel_all {ι : Sort _} {image : Nat → Prop} {c : OsCall} {t : MachineData} {input : Option Input}
    {P : BitVec 64 → DataMem → Option Input → Prop} {Q : ι → BitVec 64 → DataMem → Option Input → Prop}
    (h : kernel image c t input P) (h' : ∀ j, kernel image c t input (Q j)) :
    kernel image c t input fun a m i => P a m i ∧ ∀ j, Q j a m i := by
  cases c with
  | openat =>
    obtain ⟨e, d, x, s, name, fails, opens⟩ := h
    have k : ∀ j, (∀ res : BitVec 64, res.msb = true → Q j res t.dmem none) ∧
        ∀ fd : BitVec 64, fd.msb = false → Q j fd t.dmem (some ⟨s, fd, .empty, false⟩) := by
      intro j
      obtain ⟨-, -, -, s', name', fails', opens'⟩ := h' j
      cases CStr.unique name name'
      exact ⟨fails', opens'⟩
    exact ⟨e, d, x, s, name, fun r n => ⟨fails r n, fun j => (k j).1 r n⟩,
      fun r n => ⟨opens r n, fun j => (k j).2 r n⟩⟩
  | read =>
    obtain ⟨f, e, d, x, m, k⟩ := h
    have k' : ∀ j, ∀ mem : DataMem, ChangedIn t.dmem t.regs.rsi.toBitVec t.regs.rdx.toNat mem →
        (∀ res : BitVec 64, res.msb = true → Q j res mem input) ∧
        (∀ bs : ByteArray, bs.size ≤ t.regs.rdx.toNat → HasAt mem t.regs.rsi.toBitVec bs.data.toList →
          Q j (BitVec.ofNat 64 bs.size) mem (some ⟨f.name, f.fd, f.bytes ++ bs, bs.isEmpty⟩)) := by
      intro j
      obtain ⟨f', e', -, -, -, k'⟩ := h' j
      cases Option.some.inj (e.symm.trans e')
      exact k'
    exact ⟨f, e, d, x, m, fun mem ch => ⟨fun r n => ⟨(k mem ch).1 r n, fun j => (k' j mem ch).1 r n⟩,
      fun bs small at_ => ⟨(k mem ch).2 bs small at_, fun j => (k' j mem ch).2 bs small at_⟩⟩⟩
  | mmap =>
    obtain ⟨a, b, c, d, fails, maps⟩ := h
    exact ⟨a, b, c, d, fun r n => ⟨fails r n, fun j => (h' j).2.2.2.2.1 r n⟩,
      fun r n => ⟨maps r n, fun j => (h' j).2.2.2.2.2 r n⟩⟩
  | madvise =>
    rcases h with ⟨e, k⟩ | ⟨e, k⟩
    · refine .inl ⟨e, fun r => ⟨k r, fun j => ?_⟩⟩
      rcases h' j with ⟨e', k'⟩ | ⟨e', k'⟩
      · exact k' r
      · rw [e] at e'; exact absurd e' (by decide)
    · refine .inr ⟨e, fun r m ch => ⟨k r m ch, fun j => ?_⟩⟩
      rcases h' j with ⟨e', k'⟩ | ⟨e', k'⟩
      · rw [e] at e'; exact absurd e' (by decide)
      · exact k' r m ch
  | write => exact fun r => ⟨h r, fun j => h' j r⟩
  | exit => exact h

theorem kernel_and {image : Nat → Prop} {c : OsCall} {t : MachineData} {input : Option Input}
    {P Q : BitVec 64 → DataMem → Option Input → Prop} (h : kernel image c t input P) (h' : kernel image c t input Q) :
    kernel image c t input fun a m i => P a m i ∧ Q a m i :=
  Doppio.Machine.kernel_mono (fun _ _ _ h => ⟨h.1, h.2 ()⟩) (kernel_all h fun _ : Unit => h')

/-! ## A step -/

/-- If each step of one kind is a run of steps of another kind, then so is each run. -/
theorem run_of_steps {State : Type} {S S' : State → (State → Prop) → Prop} {Q : State → Prop} {p : State}
    (runs : ∀ {p mid}, S p mid → Eventually S' mid p) (h : Eventually S Q p) : Eventually S' Q p := by
  induction h with
  | done p here => exact .done p here
  | step p mid now _ ih => exact eventually_trans _ _ _ _ (runs now) ih

theorem allP_and {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {P Q : Kraken.MachineState MachineData → Prop} {e : Effects} (h : V2.AllP Rd Wr Ex P e)
    (h' : e.All Q) : V2.AllP Rd Wr Ex (fun m => P m ∧ Q m) e := by
  induction e with
  | done => exact ⟨h, h'⟩
  | undefined _ ih => exact fun v => ih v (h v) (h' v)
  | require_read_access _ _ ih | require_exec_access _ _ ih | require_write_access _ _ ih =>
    exact ⟨h.1, ih () h.2 h'⟩
  | _ => exact h

variable {f : Doppio.File} {args : List (List UInt8)} {p0 p : Proc}

/-- What a step gives may be weakened. -/
theorem step_mono {P Q : Proc → Prop} (weaker : ∀ q, P q → Q q) (h : Doppio.step f p P) : Doppio.step f p Q := by
  unfold Doppio.step at h ⊢
  cases hf : f.fetch p.m.pc with
  | none => rw [hf] at h; exact h
  | some r =>
    obtain ⟨d, a⟩ := r
    rw [hf] at h
    cases d with
    | syscall =>
      obtain ⟨c, hc, h⟩ := h
      exact ⟨c, hc, Doppio.Machine.kernel_mono (fun _ _ _ hk x y z w => weaker _ (hk x y z w)) h⟩
    | jcc cc c => exact weaker _ h
    | instr i => exact Doppio.Machine.all_mono (fun _ => weaker _) _ h

/-- A checked step is a step. -/
theorem step_of_stepSafe {post : Proc → Prop} (h : stepSafe f args p0 p post) : Doppio.step f p post := by
  unfold stepSafe at h
  unfold Doppio.step
  split at h
  · exact h.elim
  · rename_i e; rw [e]; exact h.2
  · rename_i e; rw [e]; exact h
  · rename_i e; rw [e]; exact ConLecheX86.Start.all_of_allP _ h

/-- A step has an instruction. -/
theorem step_fetches {P : Proc → Prop} (h : Doppio.step f p P) : ∃ d next, f.fetch p.m.pc = some (d, next) := by
  unfold Doppio.step at h
  cases e : f.fetch p.m.pc with
  | none => rw [e] at h; exact h.elim
  | some r => exact ⟨_, _, rfl⟩

theorem stepSafe_and {P Q : Proc → Prop} (h : stepSafe f args p0 p P) (h' : Doppio.step f p Q) :
    stepSafe f args p0 p fun q => P q ∧ Q q := by
  unfold stepSafe at h ⊢
  unfold Doppio.step at h'
  cases e : f.fetch p.m.pc with
  | none => simp only [e] at h
  | some dn =>
    obtain ⟨d, next⟩ := dn
    cases d with
    | syscall =>
      simp only [e] at h h' ⊢
      obtain ⟨touch, c, number, k⟩ := h
      obtain ⟨c', number', k'⟩ := h'
      cases sysNumber_inj (number.symm.trans number')
      refine ⟨touch, c, number, ?_⟩
      have both := kernel_and k k'
      simpa only [forall_and] using both
    | jcc cc distance => simp only [e] at h h' ⊢; exact ⟨h, h'⟩
    | instr i => simp only [e] at h h' ⊢; exact allP_and h h'

/-- A process at its exit takes no other step. -/
theorem exits_stuck {status : Nat} {P : Proc → Prop} (h : Exits f p status) :
    ¬ Doppio.step f p P := by
  obtain ⟨⟨next, e⟩, number, -⟩ := h
  unfold Doppio.step
  simp only [e]
  rintro ⟨c, number', k⟩
  cases sysNumber_inj (c := c) (c' := .exit) (number'.symm.trans number)
  exact k

end Agree
