-- The lemmas under "From Doppio" follow Doppio/Safe/Step.lean, Apache License 2.0, changed: the step asks more.
module

public import Doppio.Safe.Whole

/-!
# The checked step of Doppio's start code, with what two system calls need besides

Doppio proves of its start code that every run ends safely (`ConLecheX86.Start.Safe.start_safe`). Its proof knows two
facts about the system calls that the theorem does not state: a `write` has at least one byte, and a `madvise` with
advice 4 names mapped bytes. Here the step asks for them, too (`Careful`). `Agree/Calls/Start.lean` is Doppio's proof
for this step. The names are those of Doppio, in a namespace inside Doppio's, so that its proof text can stay as it
is.
-/

@[expose] public section
namespace ConLecheX86.Start.Safe.Strict
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open ConLecheX86.Check
open Doppio (BlockIn)

/-- **What two system calls need besides `touch` and Doppio's contract**: a byte to write, mapped bytes to discard. -/
def Careful : OsCall → MachineData → Prop
  | .write, t => 0 < t.regs.rdx.toNat
  | .madvise, t => t.regs.rdx.toBitVec = 4#64 → Mapped t.dmem t.regs.rdi.toBitVec (pageUp t.regs.rsi.toNat)
  | _, _ => True

/-! ## From Doppio -/

section
variable [Host] (image Ow Ar Rd Wr : Nat → Prop)

/-- **The checked step of the process**, and `Careful` at a call of a routine. -/
def sysStepS (p : Proc) (post : Proc → Prop) : Prop :=
  Safe.sysStepS image Ow Ar Rd Wr p post ∧ ∀ c : OsCall, p.m.pc = entry c → Careful c p.m.data

variable {image Ow Ar Rd Wr}

/-- A run of the checked step of the program, continued from its end states, is a run of the checked process. -/
theorem sysS_of_stepS (E : OsEntries) {Q : MachineState → Prop} {s : MachineState} {input : Option Input}
    {post : Proc → Prop} (h : Eventually (stepS Rd Wr Host.exe) Q s)
    (hQ : ∀ m, Q m → Eventually (sysStepS image Ow Ar Rd Wr) post ⟨m, input⟩) :
    Eventually (sysStepS image Ow Ar Rd Wr) post ⟨s, input⟩ := by
  induction h with
  | done s hq => exact hQ s hq
  | step s mid ht _ ih =>
    have none : ∀ c : OsCall, s.pc ≠ entry c := fun c hc => E.noStep c s.data mid (hc ▸ all_of_allS _ ht)
    refine .step _ (fun p => mid p.m ∧ p.input = input) ⟨.inr ⟨none, ?_⟩, fun c hc => absurd hc (none c)⟩ ?_
    · have e : (fun m' : MachineState => mid m' ∧ input = input) = mid :=
        funext fun _ => propext ⟨And.left, fun h => ⟨h, rfl⟩⟩
      show stepS Rd Wr Host.exe s (fun m' : MachineState => mid m' ∧ input = input)
      rw [e]
      exact ht
    · rintro ⟨m, f⟩ ⟨hm, rfl⟩
      exact ih m hm

/-- At the address of a routine of `os.s`, its checked call is a step of the checked process. -/
theorem sysS_call (E : OsEntries) (c : OsCall) {d : MachineData} {input : Option Input} {post : Proc → Prop}
    (hc : Careful c d) (ht : touch image Ow Ar c d) (hr : BlockIn Rd d.regs.rsp.toBitVec 8)
    (h : osCall image c ⟨⟨d, entry c⟩, input⟩ (Eventually (sysStepS image Ow Ar Rd Wr) post)) :
    Eventually (sysStepS image Ow Ar Rd Wr) post ⟨⟨d, entry c⟩, input⟩ :=
  .step _ _ ⟨.inl ⟨c, rfl, fun c' hc' => (E.distinct c c' hc').symm, ht, hr, h⟩,
    fun c' hc' => E.distinct c c' hc' ▸ hc⟩ fun _ => id

/-- A run of a call of the checker, continued from its end states, is a run of the checked process. -/
theorem sysS_of_checked (E : OsEntries) {Rd' Wr' : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {Q : MachineState → Prop} {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (hR : ∀ x, Rd' x → Rd x) (hW : ∀ x, Wr' x → Wr x)
    (h : Eventually (V2.step1P Rd' Wr' Ex Host.exe) Q s)
    (hQ : ∀ m, Q m → Eventually (sysStepS image Ow Ar Rd Wr) post ⟨m, inp⟩) :
    Eventually (sysStepS image Ow Ar Rd Wr) post ⟨s, inp⟩ :=
  sysS_of_stepS E (stepS_of_checked hR hW h) hQ

end

/-- A run of the checked step that ends where runs of the checked process go on is a run of the checked process. -/
theorem sysS_run (rest : Program) [L : WellFormedLayout (ConLecheX86.Text.Start.code ++ rest)]
    {image Ow Ar Rd Wr : Nat → Prop} (E : @OsEntries (host rest)) {s : MachineState} {inp : Option Input}
    {post : Proc → Prop}
    (h : Eventually (stepS Rd Wr (ConLecheX86.Text.Start.code ++ rest).toExecutable)
      (fun m => Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) post ⟨m, inp⟩) s) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) post ⟨s, inp⟩ :=
  @sysS_of_stepS (host rest) image Ow Ar Rd Wr E _ s inp post h fun _ hm => hm

end ConLecheX86.Start.Safe.Strict
