module

public import Agree.Along.Moves
public import Agree.Process.DoppioStep

/-!
# Every return is to an address after a call

A program is laid out once as it is and many more times with some addresses moved (`Family`). If every run ends safely
in all of these layouts, then a run of the first layout and its moved copies go side by side, with the same registers
and the same memory. A return to an address that is not directly after a call would leave one of the copies at an
address where it has no instruction, and from there no run ends. So no run returns to such an address (`runs`).
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open ConLecheX86.Check ConLecheX86.Start
open ConLecheX86.Start.Safe (AllS stepS osCallS sysStepS touch)
open Doppio (BlockIn)

theorem retAddr_unique {t : MachineData} {a b : Int64} (h : RetAddr t a) (h' : RetAddr t b) : a = b := by
  obtain ⟨v, e, rfl⟩ := h
  obtain ⟨v', e', rfl⟩ := h'
  rw [Option.some.inj (e.symm.trans e')]

/-! ## A program and its moved copies -/

/-- A place where a step begins: an instruction, or a routine of the system calls. -/
def Place (H : Host) (v : Int64) : Prop :=
  (∃ k i, H.prog[k]? = some (.instr i) ∧ v = H.prog.toExecutable.addrOf k) ∨ ∃ c, v = @entry H c

/-- An address directly after a call. -/
def AfterCall (H : Host) (v : Int64) : Prop :=
  ∃ k i, H.prog[k]? = some (.instr i) ∧ isCall i = true ∧ v = H.prog.toExecutable.addrOf (k + 1)

/-- **A program `H` and copies `T j` of it, each with its addresses moved by `g j`.** -/
structure Family (H : Host) {ι : Type} (T : ι → Host) (g : ι → Int64 → Int64) (F : Kraken.Label → Bool) :
    Prop where
  base : Shape H
  shape : ∀ j, Shape (T j)
  instr : ∀ (j : ι) (k : Nat) (i : Instr), H.prog[k]? = some (.instr i) → (T j).prog[k]? = some (.instr i) ∧
    (T j).prog.toExecutable.addrOf k = g j (H.prog.toExecutable.addrOf k) ∧
    (T j).prog.toExecutable.addrOf (k + 1) = g j (H.prog.toExecutable.addrOf (k + 1))
  entry : ∀ j c, @entry (T j) c = g j (@entry H c)
  ok : ∀ (k : Nat) (i : Instr), H.prog[k]? = some (.instr i) → okInstr F i = true
  /-- A label that an instruction names is moved, too. -/
  labels : ∀ (j : ι) (k : Nat) (i : Instr), H.prog[k]? = some (.instr i) → ∀ l ∈ i.usedLabels,
    @label! (T j).prog.toExecutable.labels l = g j (@label! H.prog.toExecutable.labels l)
  /-- The labels of data are not moved. -/
  data : ∀ (j : ι) (k : Nat) (i : Instr), H.prog[k]? = some (.instr i) → ∀ l ∈ i.usedLabels, F l = true →
    g j (@label! H.prog.toExecutable.labels l) = @label! H.prog.toExecutable.labels l
  /-- An address after a call is not moved. -/
  fixed : ∀ j v, AfterCall H v → g j v = v
  /-- For any other place there is a copy that has nothing there. -/
  apart : ∀ v, Place H v → ¬ AfterCall H v → ∃ j, ¬ Place (T j) v

section
variable (H : Host) (image Ow Ar Rd Wr : Nat → Prop)

/-- **A step along the run**: the checked step at an instruction or at a routine, and each return, that of a `ret` and
that of a routine, is to an address after a call. -/
def StepAlong (p : Proc) (post : Proc → Prop) : Prop :=
  (∃ c, p.m.pc = @entry H c ∧ c ≠ .exit ∧
    osCallS image Ow Ar Rd c p fun q => AfterCall H q.m.pc ∧ post q) ∨
  ∃ k i, H.prog[k]? = some (.instr i) ∧ p.m.pc = H.prog.toExecutable.addrOf k ∧
    AllS Rd Wr (fun m => (isRet i = true → AfterCall H m.pc) ∧ post ⟨m, p.input⟩)
      (@Instr.interp H.prog.toExecutable.labels i p.m.data
        ⟨H.prog.toExecutable.addrOf k, H.prog.toExecutable.addrOf (k + 1)⟩
        (fun s => .done ⟨s, H.prog.toExecutable.addrOf (k + 1)⟩) fun a s => .done ⟨s, a⟩)

end

section
variable {H : Host} {ι : Type} {T : ι → Host} {g : ι → Int64 → Int64} {F : Kraken.Label → Bool}
  (M : Family H T g F) {image Ow Ar Rd Wr : Nat → Prop} {isFile : ZeroMeans}
include M

/-- A state that is live in the program and in every copy, at the same address, is after a call. -/
theorem Family.after_call {m : MachineState} {input : Option Input}
    (h : @Live H image Ow Ar Rd Wr isFile ⟨m, input⟩)
    (copies : ∀ j, @Live (T j) image Ow Ar Rd Wr isFile ⟨m, input⟩) : AfterCall H m.pc := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨j, dead⟩ := M.apart m.pc (live_at M.base h) no
  exact dead (live_at (H := T j) (M.shape j) (copies j))

/-- **Along every run, each return is to an address after a call**, if every run of the program and of its moved
copies ends safely. -/
theorem Family.runs {p : Proc} (h : @Live H image Ow Ar Rd Wr isFile p)
    (copies : ∀ j, @Live (T j) image Ow Ar Rd Wr isFile ⟨⟨p.m.data, g j p.m.pc⟩, p.input⟩) :
    Eventually (StepAlong H image Ow Ar Rd Wr) (@Ended H isFile) p := by
  induction h with
  | done p h => exact .done p h
  | step p mid now later ih =>
    obtain ⟨⟨s, pc⟩, input⟩ := p
    rcases now with ⟨c, at_, -, reads, slot, k⟩ | ⟨not_entry, now⟩
    · -- a system call
      dsimp only at at_ copies
      subst at_
      by_cases hc : c = .exit
      · subst hc; exact k.elim
      have copies' : ∀ j, osCallS image Ow Ar Rd c ⟨⟨s, @ConLecheX86.Start.entry (T j) c⟩, input⟩
          (@Live (T j) image Ow Ar Rd Wr isFile) := fun j =>
        live_entry (H := T j) (M.shape j) hc (by rw [M.entry]; exact copies j)
      refine .step _ (fun q => AfterCall H q.m.pc ∧ mid q ∧ ∀ j, @Live (T j) image Ow Ar Rd Wr isFile q)
        (.inl ⟨c, rfl, hc, reads, slot, ?_⟩) ?_
      · refine Doppio.Machine.kernel_mono ?_ (kernel_all k fun j => (copies' j).2.2)
        rintro res mem f ⟨⟨ra, r, k⟩, k'⟩
        refine ⟨ra, r, fun x y z w => ?_⟩
        have side : ∀ j, @Live (T j) image Ow Ar Rd Wr isFile ⟨⟨back s res mem x y z w, ra⟩, f⟩ := fun j => by
          obtain ⟨ra', r', k'⟩ := k' j
          rw [retAddr_unique r r']
          exact k' x y z w
        have ends := k x y z w
        have after := M.after_call (later _ ends) side
        exact ⟨after, after, ends, side⟩
      · rintro q ⟨after, ends, side⟩
        refine ih q ends fun j => ?_
        rw [M.fixed j _ after]
        exact side j
    · have now : AllS Rd Wr _ (Executable.step H.prog.toExecutable ⟨s, pc⟩ .done) := now
      rcases step_cases M.base.noFill s pc with ⟨k, i, hd, rfl⟩ | e | ⟨msg, e⟩
      · rw [step_at_instr hd] at now
        have copies' := fun j => by
          have t := M.instr j k i hd
          have live := copies j
          dsimp only at live
          rw [← t.2.1] at live
          exact live_instr (H := T j) (M.shape j) t.1 live
        by_cases hr : isRet i = true
        · -- a `ret`
          have both := allS_forall _ now fun j => moves_ret (L₁ := H.prog.toExecutable.labels) hr
            (p₁ := ⟨H.prog.toExecutable.addrOf k, H.prog.toExecutable.addrOf (k + 1)⟩)
            (next := fun s => .done ⟨s, H.prog.toExecutable.addrOf (k + 1)⟩) s (copies' j)
          refine .step _ (fun q => AfterCall H q.m.pc ∧ mid q ∧ ∀ j, @Live (T j) image Ow Ar Rd Wr isFile q)
            (.inr ⟨k, i, hd, rfl, allS_mono ?_ _ both⟩) ?_
          · rintro m ⟨ends, side⟩
            have after := M.after_call (later _ ends) side
            exact ⟨fun _ => after, after, ends, side⟩
          · rintro q ⟨after, ends, side⟩
            refine ih q ends fun j => ?_
            rw [M.fixed j _ after]
            exact side j
        · -- any other instruction
          have hr : isRet i = false := by simpa using hr
          have both := allS_forall _ now fun j => by
            have t := M.instr j k i hd
            have c := copies' j
            rw [t.2.1, t.2.2] at c
            exact moves (M.ok k i hd) (M.labels j k i hd) (M.data j k i hd)
              (fun call => M.fixed j _ ⟨k, i, hd, call, rfl⟩) hr s c
          refine .step _ (fun q => mid q ∧
              ∀ j, @Live (T j) image Ow Ar Rd Wr isFile ⟨⟨q.m.data, g j q.m.pc⟩, q.input⟩)
            (.inr ⟨k, i, hd, rfl, allS_mono ?_ _ both⟩) fun q hq => ih q hq.1 hq.2
          rintro m ⟨ends, side⟩
          exact ⟨fun t => absurd t (by rw [hr]; decide), ends, side⟩
      · rw [e] at now
        exact ih _ now copies
      · rw [e] at now
        exact now.elim

end

end Agree.Along
