-- The lemmas under "From Doppio" follow Doppio's proofs of `routine_runS`, `Placed.processS` and `exit_runS`
-- (Doppio/Safe/Process.lean), Apache License 2.0, changed: each step also says what its system call needs.
module

public import Agree.AlongBytes
public import Agree.CallsStart

/-!
# What the system calls need, along every run of the bytes

`CallsStart.lean` says that in any layout of the start code each `write` has a byte and each `madvise` with advice 4
names mapped bytes. `Laid.careful` carries this to the steps of the bytes. As in Doppio's `Safety`, the only
hypothesis is Doppio's theorem about the two calls of the checker's text.
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels WellFormedLayout Layout)
open Kraken.X64
open Doppio Doppio.Bytes
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start
open ConLecheX86.Start.Safe (AllS allS_iff osCallS touch_rax)
open ConLecheX86.Start.Safe.Strict (Careful)
open Doppio.Machine (Fetch movEax retq run)

variable {f : File} {code ro : Program} {args : List (List UInt8)} {p0 : Proc} {post : Proc → Prop}

/-- What the system call at the program counter needs besides Doppio's contract. -/
def CarefulAt (f : File) (p : Proc) : Prop := ∀ {next : Int64} {c : OsCall},
  f.fetch p.m.pc = some (.syscall, next) → p.m.data.regs.rax.toNat = sysNumber c → Careful c p.m.data

/-- A step of `Safety` with this. -/
def stepCareful (f : File) (args : List (List UInt8)) (p0 p : Proc) (post : Proc → Prop) : Prop :=
  stepSafe f args p0 p post ∧ CarefulAt f p

/-- It does not depend on `rax`. -/
theorem careful_rax {c : OsCall} {t : MachineData} (v : UInt64) (h : Careful c t) :
    Careful c { t with regs := { t.regs with rax := v } } := by
  cases c <;> exact h

theorem careful_other (Λ : Layer f code ro) {p : Proc} (d : Decoded) {next : Int64}
    (h : Fetch f.sections p.m.pc d next) (no : d ≠ .syscall) : CarefulAt f p :=
  fun e => absurd (Prod.mk.inj (Option.some.inj ((Laid.fetch Λ h).symm.trans e))).1 no

namespace Laid
variable {Λ : Layer f code ro} {rest : Program} [W : WellFormedLayout (Start.code ++ rest)] (P : Laid Λ rest)
include P

/-! ## From Doppio -/

/-- A call of a routine is three steps of the bytes. -/
theorem routine_careful {c : OsCall} {d : MachineData} {input : Option Input} (careful : Careful c d)
    (h : osCallS f.image (Own p0) (ArgByte args p0) (Readable f args p0) c ⟨⟨d, @entry (host rest) c⟩, input⟩
      post) :
    Eventually (stepCareful f args p0) post ⟨⟨d, @entry (host rest) c⟩, input⟩ := by
  obtain ⟨ht, hr, h⟩ := h
  have hne : c ≠ .exit := fun e => by subst e; exact h
  obtain ⟨a1, a2, hf1, hf2, -, -, more⟩ := P.routine_at c
  obtain ⟨a3, hf3, -⟩ := more hne
  have toBytes := fun {p : Proc} {post : Proc → Prop} =>
    stepSafe_of_procStepS (apart_sections Λ) (fit_sections Λ) (args := args) (p0 := p0) (p := p) (post := post)
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (Machine.sysNumber c)).toBitVec.truncate 32).zeroExtend 64) } },
        a1⟩, input⟩)
    ⟨toBytes ⟨_, a1, hf1, Machine.run_movEaxS _ _ _ _ rfl⟩, careful_other Λ (movEax _) hf1 fun e => nomatch e⟩ ?_
  rintro _ rfl
  have only : ∀ c' : OsCall, _ = Machine.sysNumber c' → c = c' :=
    fun c' hc' => Machine.sysNumber_inj ((Machine.rax_number c).symm.trans hc')
  refine .step _ (Eventually (stepCareful f args p0) post)
    ⟨toBytes ⟨.syscall, a2, hf2, fun c' hc' => ?_, c, Machine.rax_number c, ?_⟩, fun {_ c'} _ hc' => ?_⟩
    fun _ hq => hq
  · obtain rfl := only c' hc'
    exact touch_rax _ ht
  · refine Machine.kernel_mono (fun res mem f' hk rcx r11 fl z => ?_) (Machine.kernel_rax _ h)
    obtain ⟨ra, hra, hpost⟩ := hk
    refine .step _ (fun q => q = ⟨⟨back d res mem rcx r11 fl z, ra⟩, f'⟩)
      ⟨toBytes ⟨retq, a3, hf3, ?_⟩, careful_other Λ retq hf3 fun e => nomatch e⟩ ?_
    · show V2.AllP _ _ (fun _ => True) _ (run retq _ a3)
      exact Machine.run_retqS ⟨Machine.afterCall _ res mem rcx r11 fl z, a2⟩ a3 _ ra hra hr rfl
    · rintro _ rfl
      exact .done _ (hpost rcx r11 fl z)
  · obtain rfl := only c' (hc'.trans (sysNumber_eq c').symm)
    exact careful_rax _ careful

/-- A checked step of the program is one of the bytes, or a few, or none. -/
theorem step_careful {p : Proc}
    (h : @Safe.Strict.sysStepS (host rest) f.image (Own p0) (ArgByte args p0) (Readable f args p0) (Writable p0)
      p post) :
    Eventually (stepCareful f args p0) post p := by
  obtain ⟨⟨c, at_, -, call⟩ | ⟨-, now⟩, careful⟩ := h
  · obtain ⟨⟨d, pc⟩, input⟩ := p
    dsimp only at at_
    subst at_
    exact P.routine_careful (careful c rfl) call
  · have now : V2.AllP (Readable f args p0) (Writable p0) (fun _ => True) (fun m => post ⟨m, p.input⟩)
        (Executable.step (Start.code ++ rest).toExecutable p.m .done) := (allS_iff _).mp now
    rcases P.placed.step_cases p.m with ⟨d, next, hf, e⟩ | e | ⟨msg, e⟩
    · rw [e] at now
      have no : d ≠ .syscall := by rintro rfl; exact now
      refine .step p post ⟨stepSafe_of_procStepS (apart_sections Λ) (fit_sections Λ) ⟨d, next, hf, ?_⟩,
        careful_other Λ d hf no⟩ fun _ h => .done _ h
      cases d with
      | syscall => exact absurd rfl no
      | instr i => exact now
      | jcc cc rel => exact now
    · rw [e] at now
      exact .done _ now
    · rw [e] at now
      exact now.elim

/-- **Along every run from the entry the system calls get what they need.** -/
theorem careful {good : ByteArray → Prop} (h64 : System.Platform.numBits = 64)
    (h : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro) (hp : Entry f args p0) :
    Eventually (stepCareful f args p0) (fun q => ∃ status, Exits f q status) p0 := by
  obtain ⟨Kc, Kr, himg, inside, insideRo, codeSet, imageSet, holds, start⟩ := P.home.begins hp
  have run := @Safe.Strict.start_safe rest W f.image (Own p0) (ArgByte args p0) (Readable f args p0) (Writable p0)
    p0.m.data.dmem good (P.home.sets args p0) P.shape.osEntries code ro Kc Kr inside insideRo codeSet imageSet h h64
    himg holds _ args start (readingA_entry args p0)
  have pc : p0.m.pc = (Start.code ++ rest).toExecutable.addrOf 0 := by
    rw [hp.pc, Λ.entry_eq, Kraken.Executable.addrOf_zero]
    exact P.base.symm
  rw [← pc] at run
  have bytes : ∀ {Q : Proc → Prop} {q}, Eventually (@Safe.Strict.sysStepS (host rest) f.image (Own p0)
      (ArgByte args p0) (Readable f args p0) (Writable p0)) Q q → Eventually (stepCareful f args p0) Q q := by
    intro Q q run
    induction run with
    | done q h => exact .done q h
    | step q mid now _ ih => exact eventually_trans _ _ _ _ (P.step_careful now) ih
  refine eventually_trans _ _ _ _ (bytes run) fun q hq => ?_
  obtain ⟨⟨d, pc⟩, input⟩ := q
  have at_ : pc = @entry (host rest) .exit := hq.1
  subst at_
  obtain ⟨a1, a2, hf1, hf2, -⟩ := P.routine_at .exit
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (Machine.sysNumber .exit)).toBitVec.truncate 32).zeroExtend 64) } },
        a1⟩, input⟩)
    ⟨stepSafe_of_procStepS (apart_sections Λ) (fit_sections Λ) ⟨_, a1, hf1, Machine.run_movEaxS _ _ _ _ rfl⟩,
      careful_other Λ (movEax _) hf1 fun e => nomatch e⟩ ?_
  rintro _ rfl
  exact .done _ ⟨_, exits_of_machine (apart_sections Λ) (fit_sections Λ)
    ⟨⟨a2, hf2⟩, Machine.rax_number .exit, rfl⟩⟩

end Laid
end Agree.Along
