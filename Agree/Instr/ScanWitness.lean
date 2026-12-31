module

public import Agree.Instr.Scan
public import X86User.Proofs.Interp
public import X86User.Proofs.ValidHost

/-!
# A processor on which the models differ on BSR, and those on which they agree

`bsr_differs_on` in `Agree/Instr/Scan.lean` has hypotheses: a processor that may clear the upper half, and a state.
This file has both. The processor is an Intel one that Rattle's model knows only from Intel's manual (evidence level
`manual`).

`bsr_agrees_iff` says for each processor whether the models agree on `bsrl %ecx, %eax`: they do if and only if it
surely keeps the upper half (`KeepsUpperHalf`). Every AMD processor does (`amd_keeps`), and every one, Intel or AMD,
that Rattle lists by name (`keepsUpperHalf_of_measured`). Of an Intel processor known only from the manual this is
never sure (`intel_manual_admits`).
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (MachineData Reg64s)

/-! ## A state -/

/-- User code about to run `bsrl %ecx, %eax`, with zero in `ecx` and bit 32 of `rax` set. As in Rattle's model, `rip`
is the end of the instruction already. -/
def bsrUser (rip : U64) : UserRegs where
  gpr := (Table.const 0#64).set .rax 0x100000000#64
  rip := rip
  flags := .ofBits 0#64
  systemFlags := .ofBits 0#64
  es := .null 0#2
  cs := .flatCode64 (.null 3#2) 3#2
  ss := .flatData (.null 3#2) 3#2
  ds := .null 0#2
  fs := .null 0#2
  gs := .null 0#2
  vec := .const 0#512
  mask := .const 0#64
  x87 := .initial
  mxcsr := .initial
  tiles := .initial
  pkru := 0#32
  ssp := 0#64

/-- The same state in Kraken's model, with no memory. All other registers and all flags are zero. -/
def bsrKraken : MachineData where
  regs := { rax := 0x100000000 }

/-- The surroundings: the processors `c`, and no memory. -/
def bsrEnv (c : UserConfig) (rip : U64) : WpEnv :=
  ⟨c, .const none, ⟨fun _ => True, fun _ => True, fun _ => False⟩, fun _ _ => True,
    ⟨c.cfg.cpu 0, ⟨bsrUser rip, c.systemRegs 0, .initial⟩⟩⟩

theorem bsr_state (c : UserConfig) (p : Std.Rco Int64) :
    let r : Regs := ⟨bsrUser p.upper.toBitVec, c.systemRegs 0, .initial⟩
    At (bsrEnv c p.upper.toBitVec) (fun _ => True) (fun _ => True) p r ⟨r, .const 0#8, false⟩ bsrKraken r
      ⟨r, .const 0#8, false⟩ := by
  have plain : Plain (bsrUser p.upper.toBitVec) :=
    ⟨rfl, rfl, rfl, rfl, (by decide : nullDataSegments (bsrUser 0#64)), (by decide : 0 < 2 ^ 47 - pageBytes)⟩
  refine ⟨⟨⟨plain, c.userMode 0, rfl⟩, rfl, rfl, ⟨fun g => by cases g <;> rfl, rfl, ?_⟩, rfl⟩,
    ⟨fun _ _ _ _ _ found => (nomatch found), plain, rfl, trivial, fun _ _ _ _ _ _ => trivial⟩⟩
  exact ⟨fun _ held => absurd held (by simp [bsrKraken]), fun _ _ held => by simp [bsrKraken] at held,
    fun _ held => absurd held (by simp [bsrKraken])⟩

/-! ## Where the models agree -/

section
variable [Labels] {c : UserConfig} {p : Std.Rco Int64}

/-- Whatever Rattle's model lets `bsrl %ecx, %eax` do on the processors `c`, Kraken's allows. -/
def BsrAgrees (c : UserConfig) (p : Std.Rco Int64) : Prop :=
  CoversOn (· = c) p (.bsr (.low .rax .W32) (.reg (.low .rcx .W32)))
    (.bitOps (.scan .high .b32 .rax (.reg (.low .rcx))))

/-- **Exactly the processors that surely keep the upper half agree with Kraken's model** on `bsrl %ecx, %eax`. -/
theorem bsr_agrees_iff : BsrAgrees c p ↔ KeepsUpperHalf c := by
  constructor
  · intro agrees
    cases choice : (c.cfg.profile .zeroScanClearsUpperHalf).admits true with
    | false => exact choice
    | true =>
      exact absurd agrees (bsr_differs_on (s := bsrEnv c p.upper.toBitVec) choice (bsr_state c p) rfl (by decide))
  · intro keeps s late W post k r x same
    exact covers_bsr_on (o := .reg (.low .rcx .W32)) rfl trivial s late W post k r x (same ▸ keeps)

/-- Every AMD processor keeps the upper half, also one known only from the manual. `Exact` says that the profile has
no more behaviour than the processors show. -/
theorem amd_keeps {e : Evidence} (exact' : c.cfg.Exact e) (amd : ∀ i, (c.cfg.cpu i).vendor = .amd) :
    KeepsUpperHalf c := by
  cases a : (c.cfg.profile .zeroScanClearsUpperHalf).admits true with
  | false => exact a
  | true =>
    exfalso
    obtain ⟨i, shows⟩ := exact'.least _ _ a
    unfold CpuModel.profile at shows
    rw [amd i] at shows
    cases e with
    | manual => revert shows; decide
    | measured family => revert shows; unfold Profile.seenOn; cases family <;> decide

/-- An Intel processor known only from Intel's manual may always clear it. -/
theorem intel_manual_admits (valid : c.cfg.Valid .manual) {i} (intel : (c.cfg.cpu i).vendor = .intel) :
    ¬ KeepsUpperHalf c := by
  have covers := valid.profileCovers i .zeroScanClearsUpperHalf
  unfold CpuModel.profile at covers
  rw [intel] at covers
  unfold KeepsUpperHalf
  revert covers
  generalize c.cfg.profile .zeroScanClearsUpperHalf = policy
  cases policy <;> decide

/-- **The models differ on every machine with an Intel processor at the evidence level `manual`.** -/
theorem bsr_differs_intel (valid : c.cfg.Valid .manual) {i} (intel : (c.cfg.cpu i).vendor = .intel) :
    ¬ BsrAgrees c p := fun agrees => intel_manual_admits valid intel (bsr_agrees_iff.1 agrees)

/-- **There is such a machine**, with no hypothesis left: a host that Rattle calls valid at the evidence level
`manual`, all of whose processors are Intel's. On it the models differ on `bsrl %ecx, %eax` at every address. -/
theorem bsr_differs_closed : ∃ h : Linux.Host, h.Valid .manual ∧ (∀ i, (h.cfg.cpu i).vendor = .intel) ∧
    ∀ p, ¬ BsrAgrees h.config p :=
  have valid := plain_valid (c := 0) (e := .manual) (by decide)
  ⟨plainHost 0 .manual, valid, fun _ => rfl, fun _ => bsr_differs_intel valid.config.config (i := 0) rfl⟩
end

end Agree
