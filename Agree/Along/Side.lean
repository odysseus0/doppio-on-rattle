module

public import Agree.Along.Good
public import Agree.Reads

/-!
# The hypothesis `safe` of `doppio_carried`

`Agree/Reads.lean` fixes the conditions of a run of Doppio's binary (`side`). `binary_safe` gives the hypothesis
`safe` of `doppio_carried` for them. What the system calls need (`Side.calls`) does not come from here: `binary_safe`
takes it along the run, and `Agree/Calls/Facts.lean` proves it for `CallFacts`.
-/

@[expose] public section
namespace Agree.Along
open Kraken.X64
open Doppio Doppio.Bytes Doppio.Bytes.Binary
open ConLecheX86.Check ConLecheX86.Start

/-- What the system calls need, at one state. -/
def CallsMeet (calls : OsCall → MachineData → Prop) (p : Proc) : Prop :=
  ∀ {next : Int64} {c : OsCall}, binary.fetch p.m.pc = some (.syscall, next) →
    p.m.data.regs.rax.toNat = sysNumber c → calls c p.m.data

/-- The three conditions are those of `side`. -/
theorem Good.meets {calls : OsCall → MachineData → Prop} {p : Proc} (good : Good p) (met : CallsMeet calls p) :
    (side calls).Meets binary p := by
  refine ⟨good.starts, fun {w op next} e => ?_, met⟩
  cases op with
  | bsr g o => exact good.scans e
  | ret => exact good.low e
  | _ => trivial

/-- The end of a run of the binary. -/
def Ends (q : Proc) : Prop := ∃ status, Exits binary q status

variable {args : List (List UInt8)} {p0 : Proc}

/-- What is good along the run meets `side`, if the system calls get what `calls` asks. -/
theorem side_of_good {calls : OsCall → MachineData → Prop} {p : Proc}
    (run : Eventually (stepGood args p0) (fun q => StartsAt binary q.m.pc ∧ Ends q) p)
    (met : Eventually (fun p post => Doppio.step binary p post ∧ CallsMeet calls p) Ends p) :
    Eventually (doppio binary args p0 (side calls)).step (fun q => (side calls).starts q.m.pc ∧ Ends q) p := by
  induction run with
  | done p here => exact .done p ⟨starts_iff.2 here.1, here.2⟩
  | step p mid now _ ih =>
    cases met with
    | done _ here => exact .done _ ⟨now.2.starts, here⟩
    | step _ mid' now' later =>
      exact .step _ _ ⟨stepSafe_and now.1 now'.1, now.2.meets now'.2⟩ fun y m => ih y m.1 (later y m.2)

section
variable {code ro : Program}

/-- **The hypothesis `safe` of `doppio_carried`**, for Doppio's binary and the conditions `side`. The system calls
need `calls`, which holds along the run. -/
theorem binary_safe (Λ : Layer binary code ro) (names : Λ.labels = labels) (forms : Forms code)
    (h64 : System.Platform.numBits = 64) (h : Strong.TwoStepStatementOf code ro) (hp : Entry binary args p0)
    {calls : OsCall → MachineData → Prop}
    (met : Eventually (fun p post => Doppio.step binary p post ∧ CallsMeet calls p)
      (fun q => ∃ status, Exits binary q status) p0) :
    Eventually (doppio binary args p0 (side calls)).step
      (fun q => (side calls).starts q.m.pc ∧ ∃ status, Exits binary q status) p0 :=
  side_of_good (binary_along Λ names forms h64 h hp) met

end
end Agree.Along
