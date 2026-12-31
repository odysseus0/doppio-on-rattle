module

public import Agree.Along.Side
public import Agree.Calls.Run
public import Agree.Process.Kernel

/-!
# The hypothesis `safe` of `doppio_carried`, with what the system calls need

`binary_safe_facts` is `binary_safe` for `CallFacts`, with the condition on the calls proved. Doppio's theorems do not
state these facts, but its proof about the start code has them, and `Agree/Calls/Start.lean` is that proof with the
two facts in the step.
-/

@[expose] public section
namespace Agree.Along
open Kraken.X64
open Doppio Doppio.Bytes Doppio.Bytes.Binary
open ConLecheX86.Check ConLecheX86.Start

theorem facts_of_careful {c : OsCall} {t : MachineData} (h : Safe.Strict.Careful c t) : CallFacts c t := by
  cases c <;> exact h

variable {args : List (List UInt8)} {p0 : Proc} {code ro : Program}

theorem meets_of_careful {Q : Proc → Prop} {p : Proc} (run : Eventually (stepCareful binary args p0) Q p) :
    Eventually (fun p post => Doppio.step binary p post ∧ CallsMeet CallFacts p) Q p := by
  exact run_of_steps (fun now => .step _ _
    ⟨step_of_stepSafe now.1, fun e number => facts_of_careful (now.2 e number)⟩ fun q => .done q) run

/-- **Along every run of the binary each system call gets what Rattle needs**: a `write` has at least one byte, and a
`madvise` with advice 4 names mapped bytes. -/
theorem binary_calls (Λ : Layer binary code ro) (h64 : System.Platform.numBits = 64)
    (h : Strong.TwoStepStatementOf code ro) (hp : Entry binary args p0) :
    Eventually (fun p post => Doppio.step binary p post ∧ CallsMeet CallFacts p)
      (fun q => ∃ status, Exits binary q status) p0 := by
  obtain ⟨closed, parse, fold, calls, -⟩ := h
  have chain := Λ.chain closed.base parse fold
  exact meets_of_careful
    (@Laid.careful binary code ro args p0 Λ _ chain.wfl (laid_of_chain Λ chain) _ h64 calls hp)

/-- **The hypothesis `safe` of `doppio_carried`** for `CallFacts`: nothing is asked of the calls. -/
theorem binary_safe_facts (Λ : Layer binary code ro) (names : Λ.labels = labels) (forms : Forms code)
    (h64 : System.Platform.numBits = 64) (h : Strong.TwoStepStatementOf code ro) (hp : Entry binary args p0) :
    Eventually (doppio binary args p0 (side CallFacts)).step
      (fun q => (side CallFacts).starts q.m.pc ∧ ∃ status, Exits binary q status) p0 :=
  binary_safe Λ names forms h64 h hp (binary_calls Λ h64 h hp)

end Agree.Along
