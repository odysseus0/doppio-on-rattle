-- Written by harness/gen_calls.py from Doppio/Safe/{Fail,Args,Setup,Calls,Whole}.lean of Doppio. Do not edit.
-- Copyright of the text: Doppio's authors, Apache License 2.0. Changed: the step is that of Agree/CallsStep.lean, and
-- each system call shows what this step asks besides.
module

public import Agree.CallsStep
import all Doppio.Start.Text
import Doppio.Safe.Tactic
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# Doppio's proof about its start code, with what two system calls need besides
-/

open Kraken.X64

@[expose] public section
namespace ConLecheX86.Start.Safe.Strict
open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap
open Doppio (BlockIn)

/-! ## Fail -/

section
variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem) (isFile : ZeroMeans)

/-- 211: `movl $125, %edi; callq os_exit`. -/
theorem die_exit (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 211⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inr rfl, fun h => absurd h not_125⟩)

/-- 207: the usage line, then `die_exit`. -/
theorem die_usage (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 207⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .write _ _ _ (Nat.succ_pos _) ⟨Or.inr rfl, blockIn_rip G.usage⟩
    (blockIn_mono G.wr_rd hw) ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 211, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_exit rest image Ow Ar Rd Wr isFile E _ inp (cell_back hc) (slot_back hw)

/-- 203: the reason, then `die_usage`. -/
theorem die_why (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8)
    (hmsg : BlockIn image d.regs.r14.toBitVec d.regs.r15.toNat) (some : 0 < d.regs.r15.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 203⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .write _ _ _ some ⟨Or.inr rfl, hmsg⟩
    (blockIn_mono G.wr_rd hw) ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 207, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_usage rest image Ow Ar Rd Wr M0 isFile G E _ inp (cell_back hc) (slot_back hw)

theorem die_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8)
    (hmsg : BlockIn image d.regs.r14.toBitVec d.regs.r15.toNat) (some : 0 < d.regs.r15.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 198⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .write _ _ _ (Nat.succ_pos _) ⟨Or.inr rfl, blockIn_rip G.doppio⟩
    (blockIn_mono G.wr_rd hw) ?_
  intro res
  refine ⟨(Start.code ++ rest).toExecutable.addrOf 203, retAddr_storeInt hc _, ?_⟩
  intro rcx r11 fl z
  exact die_why rest image Ow Ar Rd Wr M0 isFile G E _ inp (cell_back hc) (slot_back hw) hmsg some

/-- 162 (`_start__no_map`): the reason's address and length, then `die_run`. -/
theorem die_no_map (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 162⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_map) (Nat.succ_pos _))

/-- 166 (`_start__bad_number`): the reason's address and length, then `die_run`. -/
theorem die_bad_number (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (d : MachineData) (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 166⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.bad_number) (Nat.succ_pos _))

/-- 170 (`_start__unknown`): the reason's address and length, then `die_run`. -/
theorem die_unknown (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 170⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.unknown) (Nat.succ_pos _))

/-- 174 (`_start__no_file`): the reason's address and length, then `die_run`. -/
theorem die_no_file (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 174⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_file) (Nat.succ_pos _))

/-- 178 (`_start__no_open`): the reason's address and length, then `die_run`. -/
theorem die_no_open (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 178⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_open) (Nat.succ_pos _))

/-- 182 (`_start__no_read`): the reason's address and length, then `die_run`. -/
theorem die_no_read (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 182⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_read) (Nat.succ_pos _))

/-- 102 (`_start__too_large`): the reason's address and length, then `die_run`. -/
theorem die_too_large (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 102⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.too_large) (Nat.succ_pos _))

/-- 186 (`_start__parse_accept`): the reason's address and length, then `die_run`. -/
theorem die_parse_accept (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (d : MachineData) (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 186⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.parse_accept) (Nat.succ_pos _))

/-- 190 (`_start__no_give_back`): the reason's address and length, then `die_run`. -/
theorem die_no_give_back (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (d : MachineData) (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 190⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.no_give_back) (Nat.succ_pos _))

/-- 194 (`_start__bad_code`): the reason's address and length, then `die_run`. -/
theorem die_bad_code (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 194⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 3
  tactic =>
  rw [lbl_die rest]
  exact .done _ (die_run rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw (blockIn_rip G.bad_code) (Nat.succ_pos _))

/-- 160: `movq %r14, %rdi; callq os_exit`: the exit with the answer. -/
theorem answer_exit (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64)) (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8)
    (h4 : d.regs.r14.toNat < 4) (hacc : d.regs.r14.toNat = 0 → Accepts isFile inp) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 160⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  exact .done _ (.done _ ⟨rfl, Or.inl h4, hacc⟩)

/-- 150 (`_start__answer`): the answer in `rax`. Above 3: the failure line. Else the answer's line, then
`answer_exit`. -/
theorem answer_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (hc : Cell d.dmem (d.regs.rsp.toBitVec - 8#64))
    (hw : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8)
    (hacc : d.regs.rax.toNat = 0 → Accepts isFile inp) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 150⟩, inp⟩ := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 3#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  by_cases hgt : (3#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact .done _ (die_bad_code rest image Ow Ar Rd Wr M0 isFile G E _ inp hc hw)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    have hle : d.regs.rax.toNat ≤ 3 := by
      show d.regs.rax.toBitVec.toNat ≤ 3
      omega
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .write _ _ _ (Nat.succ_pos _) ⟨Or.inl rfl, verdict_line hle G.verdict⟩
      (blockIn_mono G.wr_rd hw) ?_
    intro res
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 160, retAddr_storeInt hc _, ?_⟩
    intro rcx r11 fl z
    refine answer_exit rest image Ow Ar Rd Wr isFile E _ inp (cell_back hc) (slot_back hw) ?_ hacc
    show d.regs.rax.toBitVec.toNat < 4
    omega

end

/-! ## Args -/

section
variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem) (isFile : ZeroMeans)

/-- **The reading of the command line, checked.** -/
def ArgsRead : Prop :=
  ∀ (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (p : Proc), StartState rest image himg args p →
    ReadingA Ar Wr M0 args p.m.data.regs.rsp.toBitVec p.m.data.dmem →
    (∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) →
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg none) p

/-- A run that ends is a run that ends the reading of the command line. -/
theorem die_goal {himg : X86WP.Heap.Heap} {inp : Option Input} {p : Proc}
    (h : Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile) p) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp) p :=
  eventually_weaken _ _ _ _ (fun _ h => Or.inl h) h

def Next (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (inp : Option Input) (i : Nat) :
    Prop :=
  ∀ d' : MachineData, Reading image himg args sp d'.regs d'.df d'.dmem →
    ReadingA Ar Wr M0 args sp d'.dmem → NamedA Ar d'.dmem d'.regs.rbx.toBitVec →
    (1 ≤ d'.regs.r12.toNat ∧ d'.regs.r12.toNat ≤ 65536) →
    i < d'.regs.rbp.toNat → Named args sp d'.dmem d'.regs.rbx.toBitVec d'.regs.rbp.toNat →
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩

/-- 59 (`_start__next`): the next argument: `incq %rbp`, and back to the loop's head. -/
theorem next_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hg : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 59⟩, inp⟩ := by
  have hb := hR.argv.1
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  try rw [lbl_arg rest]
  rename_i vr str
  have hvr : vr = d.regs.rbp.toBitVec + 1 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have e2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
  have hidx : vr.toNat = d.regs.rbp.toNat + 1 := by
    rw [hvr, BitVec.toNat_add, e1]
    omega
  refine .done _ (hnext _ (hR.regs rfl rfl) hA hNA hg ?_ ?_)
  · show i < vr.toNat
    omega
  · show Named args sp d.dmem d.regs.rbx.toBitVec vr.toNat
    rw [hidx]
    exact hN

/-- 55 (`_start__file`): an argument that does not begin with `-`: a failure if a file was named already. Else
it is the FILE of the command line, and `rbx` becomes its address; then the next argument. -/
theorem file_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hd : s.head? ≠ some 45)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 55⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  refine allS_ite (fun _ => ?_) (fun hz => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have h0 : d.regs.rbx.toBitVec = 0#64 := by
      rw [← hvt]
      apply Classical.byContradiction
      intro hn
      apply hz
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact hn
    sym =>
    kstep 1
    tactic =>
    refine .done _ (next_run rest image Ow Ar Rd Wr M0 isFile E _ inp himg args sp i (hR.toReading.regs rfl rfl)
      hA ?_ hR.gib (Nat.le_of_eq hR.idx.symm) (by rw [hR.idx]; exact hR.lt) ?_ hnext)
    · show NamedA Ar d.dmem d.regs.rsi.toBitVec
      intro _ path hc x hx
      exact hsA x (by rw [CStr.unique hR.str hc]; exact hx)
    · show Named args sp d.dmem d.regs.rsi.toBitVec (d.regs.rbp.toNat + 1)
      rw [hR.idx]
      exact hR.named.file h0 hR.arg hd hR.str hR.nz hR.off

/-- 49 (`_start__number`): the end of the number of GiB: 0 or above 65536 is a failure; else the next
argument. -/
theorem number_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 49⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.r12.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  refine allS_ite (fun _ => ?_) (fun hz => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_bad_number rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
  · have hpos : 1 ≤ d.regs.r12.toBitVec.toNat := by
      apply Classical.byContradiction
      intro hn
      apply hz
      rw [hvt, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [show (BitVec.zero 64).toNat = 0 from rfl]
      omega
    sym =>
    kstep 2
    tactic =>
    rename_i v st
    have hv : v = d.regs.r12.toBitVec - 65536#64 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value v st
    subst hv
    rw [ja_cond]
    by_cases hgt : (65536#64 : BitVec 64).toNat < d.regs.r12.toBitVec.toNat
    · simp only [hgt, decide_true, ↓reduceIte]
      exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
        (die_bad_number rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      try rw [lbl_next rest]
      have e : (65536#64 : BitVec 64).toNat = 65536 := rfl
      exact .done _ (next_run rest image Ow Ar Rd Wr M0 isFile E _ inp himg args sp i (hR.regs rfl rfl) hA hNA
        ⟨hpos, by show d.regs.r12.toBitVec.toNat ≤ 65536; omega⟩ hi hlt hN hnext)

/-- 36 (`_start__digit`), one round of the loop over the bytes of the number of GiB. -/
theorem digit_body (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (t : List UInt8) (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hs : CStr d.dmem d.regs.rsi.toBitVec t)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ t.length → Ar x.toNat)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i)
    (hloop : ∀ (c : UInt8) (t' : List UInt8) (d' : MachineData), t = c :: t' →
      Reading image himg args sp d'.regs d'.df d'.dmem →
      ReadingA Ar Wr M0 args sp d'.dmem → NamedA Ar d'.dmem d'.regs.rbx.toBitVec → i ≤ d'.regs.rbp.toNat →
      d'.regs.rbp.toNat < args.length → CStr d'.dmem d'.regs.rsi.toBitVec t' →
      (∀ x : BitVec 64, (x - d'.regs.rsi.toBitVec).toNat ≤ t'.length → Ar x.toNat) →
      Named args sp d'.dmem d'.regs.rbx.toBitVec (d'.regs.rbp.toNat + 1) →
      Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
        ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩ := by
  have hfs := hs.sep (K := 0) (k := 0) rfl (Nat.zero_le _)
  have hacc := str_acc hs (fun x hx => G.ar_rd _ (hsA x hx)) (K := 0) (k := 0) rfl (Nat.zero_le _)
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 2
  tactic =>
  refine allS_ite (fun hz => ?_) (fun hz => ?_)
  · exact .done _ (number_run rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i (hR.regs rfl rfl) hA hNA
      hi hlt hN hnext)
  · rename_i vt _
    have hvt : vt = BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes [cbyte t 0])))) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    have hne : (cbyte t 0).toBitVec ≠ 0#8 := by
      intro h0
      apply hz
      rw [hvt, byte_val, h0]
      rfl
    have hlen : 0 + 1 ≤ t.length := cbyte_lt rfl hne
    obtain ⟨c, t', rfl⟩ : ∃ c t', t = c :: t' := by
      cases t with
      | nil => exact absurd hlen (by simp)
      | cons c t' => exact ⟨c, t', rfl⟩
    sym =>
    kstep 3
    tactic =>
    refine allS_ite (fun _ => ?_) (fun _ => ?_)
    · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
        (die_bad_number rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
    · sym =>
      kstep 2
      tactic =>
      refine allS_ite (fun _ => ?_) (fun _ => ?_)
      · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
          (die_bad_number rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
      · sym =>
        kstep 4
        tactic =>
        try rw [lbl_digit rest]
        refine .done _ (hloop c t' _ rfl (hR.regs rfl rfl) hA hNA hi hlt ?_ ?_ hN)
        · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
            BitVec.setWidth_eq]
          exact hs.tail
        · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
            BitVec.setWidth_eq]
          exact tail_in hs hsA

/-- 36 (`_start__digit`): the loop over the bytes of the number of GiB ends the reading of the command line, by
induction on the bytes left. -/
theorem digit_loop (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) (t : List UInt8) :
    ∀ d : MachineData, Reading image himg args sp d.regs d.df d.dmem →
      ReadingA Ar Wr M0 args sp d.dmem → NamedA Ar d.dmem d.regs.rbx.toBitVec → i ≤ d.regs.rbp.toNat →
      d.regs.rbp.toNat < args.length → CStr d.dmem d.regs.rsi.toBitVec t →
      (∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ t.length → Ar x.toNat) →
      Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1) →
      Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩ := by
  induction t with
  | nil =>
    intro d hR hA hNA hi hlt hs hsA hN
    exact digit_body rest image Ow Ar Rd Wr M0 isFile G E d inp himg args sp i [] hR hA hNA hi hlt hs hsA hN hnext
      (fun c t' d' he => absurd he (by simp))
  | cons c t ih =>
    intro d hR hA hNA hi hlt hs hsA hN
    refine digit_body rest image Ow Ar Rd Wr M0 isFile G E d inp himg args sp i (c :: t) hR hA hNA hi hlt hs hsA
      hN hnext ?_
    intro c' t' d' he hR' hA' hNA' hi' hlt' hs' hsA' hN'
    obtain ⟨-, rfl⟩ := List.cons.inj he
    exact ih d' hR' hA' hNA' hi' hlt' hs' hsA' hN'

/-- 32: after `--work-gib`: no argument follows: a failure. Else the next argument is the number: its address
is read, the number starts at 0, and the loop over its bytes begins (`digit_loop`). -/
theorem work_arg_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hi : i ≤ d.regs.rbp.toNat)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 32⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  rename_i v st
  have hv : v = d.regs.rbp.toBitVec - d.regs.r14.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [jae_cond]
  by_cases hge : d.regs.r14.toBitVec.toNat ≤ d.regs.rbp.toBitVec.toNat
  · simp only [hge, decide_true, ↓reduceIte]
    exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : d.regs.rbp.toNat < args.length := by
      have h1 : d.regs.r14.toBitVec.toNat = args.length := hR.argc
      have h2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
      omega
    obtain ⟨p, hc, -, -, hpA, hacc, hsep⟩ := arg_sepS rest Ow Ar Rd Wr M0 G hR hA hlt rfl
    sym =>
    kstep 1
    case h_mem => tactic => exact hsep
    case h_len => tactic => exact Int.toBytes_length _ _
    case h_acc => tactic => exact hacc
    kstep 1
    tactic =>
    refine .done _ (digit_loop rest image Ow Ar Rd Wr M0 isFile G E inp himg args sp i hnext
      (args[d.regs.rbp.toNat]'hlt) _ (hR.regs rfl rfl) hA hNA hi hlt ?_ ?_ hN)
    · show CStr d.dmem (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))) _
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
      exact hc
    · show ∀ x : BitVec 64, (x - BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))).toNat ≤ _ → _
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
      exact hpA

/-- 31: `--work-gib` was read: `incq %rbp`, then `work_arg_run`. -/
theorem work_inc_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hidx : d.regs.rbp.toNat = i)
    (hlt : i < args.length) (hN : Named args sp d.dmem d.regs.rbx.toBitVec (i + 2))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 31⟩, inp⟩ := by
  have hb := hR.argv.1
  apply sysS_run rest E
  sym =>
  kstep 1
  tactic =>
  rename_i vr str
  have hvr : vr = d.regs.rbp.toBitVec + 1 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have e2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
  have hidx' : vr.toNat = i + 1 := by
    rw [hvr, BitVec.toNat_add, e1]
    omega
  refine .done _ (work_arg_run rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i (hR.regs rfl rfl) hA hNA
    ?_ ?_ hnext)
  · show i ≤ vr.toNat
    omega
  · show Named args sp d.dmem d.regs.rbx.toBitVec (vr.toNat + 1)
    rw [hidx']
    exact hN

/-- 29: the byte 10 of the argument against the zero byte of `--work-gib`; another byte is a failure. -/
theorem cmp_b10 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 10 ≤ s.length)
    (hp : Pre s workGib 10)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 29⟩, inp⟩ := by
  have hfs := hR.str.sep (10 : Int64) (k := 10) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (10 : Int64) (k := 10) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 10).toBitVec = 0#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 10) 0#8).trans (decide_eq_true hn))
    have hs : s = workGib := eq_of_pre hR.str.2.1 (by decide) (hp.succ hbc rfl)
    exact .done _ (work_inc_run rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i hR.toReading hA
      hNA hR.idx hR.lt (hR.named.work (hs ▸ hR.arg)) hnext)

/-- 27: the byte 9 of the argument against 'b' of `--work-gib`; another byte is a failure. -/
theorem cmp_b9 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 9 ≤ s.length)
    (hp : Pre s workGib 9)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 27⟩, inp⟩ := by
  have hfs := hR.str.sep (9 : Int64) (k := 9) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (9 : Int64) (k := 9) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 9).toBitVec = 98#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 9) 98#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b10 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 25: the byte 8 of the argument against 'i' of `--work-gib`; another byte is a failure. -/
theorem cmp_b8 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 8 ≤ s.length)
    (hp : Pre s workGib 8)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 25⟩, inp⟩ := by
  have hfs := hR.str.sep (8 : Int64) (k := 8) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (8 : Int64) (k := 8) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 8).toBitVec = 105#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 8) 105#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b9 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 23: the byte 7 of the argument against 'g' of `--work-gib`; another byte is a failure. -/
theorem cmp_b7 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 7 ≤ s.length)
    (hp : Pre s workGib 7)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 23⟩, inp⟩ := by
  have hfs := hR.str.sep (7 : Int64) (k := 7) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (7 : Int64) (k := 7) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 7).toBitVec = 103#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 7) 103#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b8 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 21: the byte 6 of the argument against '-' of `--work-gib`; another byte is a failure. -/
theorem cmp_b6 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 6 ≤ s.length)
    (hp : Pre s workGib 6)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 21⟩, inp⟩ := by
  have hfs := hR.str.sep (6 : Int64) (k := 6) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (6 : Int64) (k := 6) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 6).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 6) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b7 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 19: the byte 5 of the argument against 'k' of `--work-gib`; another byte is a failure. -/
theorem cmp_b5 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 5 ≤ s.length)
    (hp : Pre s workGib 5)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 19⟩, inp⟩ := by
  have hfs := hR.str.sep (5 : Int64) (k := 5) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (5 : Int64) (k := 5) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 5).toBitVec = 107#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 5) 107#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b6 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 17: the byte 4 of the argument against 'r' of `--work-gib`; another byte is a failure. -/
theorem cmp_b4 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 4 ≤ s.length)
    (hp : Pre s workGib 4)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 17⟩, inp⟩ := by
  have hfs := hR.str.sep (4 : Int64) (k := 4) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (4 : Int64) (k := 4) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 4).toBitVec = 114#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 4) 114#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b5 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 15: the byte 3 of the argument against 'o' of `--work-gib`; another byte is a failure. -/
theorem cmp_b3 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 3 ≤ s.length)
    (hp : Pre s workGib 3)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 15⟩, inp⟩ := by
  have hfs := hR.str.sep (3 : Int64) (k := 3) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (3 : Int64) (k := 3) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 3).toBitVec = 111#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 3) 111#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b4 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 13: the byte 2 of the argument against 'w'; another byte is a failure. -/
theorem cmp_b2 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 2 ≤ s.length)
    (hp : Pre s workGib 2)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 13⟩, inp⟩ := by
  have hfs := hR.str.sep (2 : Int64) (k := 2) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (2 : Int64) (k := 2) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 2).toBitVec = 119#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 2) 119#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b3 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 11: the byte 1 of the argument against '-'; another byte is a failure. -/
theorem cmp_b1 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 1 ≤ s.length)
    (hp : Pre s workGib 1)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 11⟩, inp⟩ := by
  have hfs := hR.str.sep (1 : Int64) (k := 1) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (1 : Int64) (k := 1) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 1).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 1) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b2 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 9: the byte 0 of the argument against '-'; another byte: the argument does not begin with `-`
(`file_run`). -/
theorem cmp_b0 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 0 ≤ s.length)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 9⟩, inp⟩ := by
  have hfs := hR.str.sep (0 : Int64) (k := 0) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (0 : Int64) (k := 0) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun hne => ?_) (fun hc => ?_)
  · have hd : (cbyte s 0).toBitVec ≠ 45#8 := of_decide_eq_true ((jne_cond (cbyte s 0) 45#8).symm.trans hne)
    exact .done _ (file_run rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA (head_ne hd)
      hnext)
  · have hbc : (cbyte s 0).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 0) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b1 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) ((Pre.zero s workGib).succ hbc rfl) hnext)

/-- 5 (`_start__arg`), one round of the loop over the arguments: no argument is left: `_start__parsed`, in the
state `Parsed`. Else the argument's address is read and its bytes are compared (`cmp_b0`). -/
theorem arg_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hg : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec d.regs.rbp.toNat)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path)
    (hnext : d.regs.rbp.toNat < args.length →
      Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp d.regs.rbp.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  rename_i v st
  have hv : v = d.regs.rbp.toBitVec - d.regs.r14.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [jae_cond]
  by_cases hge : d.regs.r14.toBitVec.toNat ≤ d.regs.rbp.toBitVec.toNat
  · simp only [hge, decide_true, ↓reduceIte]
    exact .done _ (.done _ (Or.inr ⟨rfl, rfl, Reading.parsed
      (d := { regs := d.regs, zmms := d.zmms, status := st, df := d.df, dmem := d.dmem }) hR hg hN hfile,
      hNA, hA.slotAt hR.rsp, hA.mono⟩))
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : d.regs.rbp.toNat < args.length := by
      have h1 : d.regs.r14.toBitVec.toNat = args.length := hR.argc
      have h2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
      omega
    obtain ⟨p, hc, hnz, hoff, hpA, hacc, hsep⟩ := arg_sepS rest Ow Ar Rd Wr M0 G hR hA hlt rfl
    sym =>
    kstep 1
    case h_mem => tactic => exact hsep
    case h_len => tactic => exact Int.toBytes_length _ _
    case h_acc => tactic => exact hacc
    kstep 0
    tactic =>
    have e : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt)) = p := BitVec.ofInt_ofBytes_toBytes 64 8 rfl p
    refine .done _ (cmp_b0 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp _
      (args[d.regs.rbp.toNat]'hlt)
      ⟨hR.regs rfl rfl, hg, rfl, hlt, ?_, List.getElem?_eq_getElem hlt, ?_, ?_, hN⟩ hA ?_ hNA (Nat.zero_le _)
      (hnext hlt))
    · show CStr d.dmem (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))) _
      rw [e]
      exact hc
    · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt)) ≠ 0#64
      rw [e]
      exact hnz
    · show ∀ x : BitVec 64, (x - BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))).toNat ≤ _ → _
      rw [e]
      exact hoff
    · show ∀ x : BitVec 64, (x - BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))).toNat ≤ _ → _
      rw [e]
      exact hpA

/-- 5 (`_start__arg`): the loop over the arguments ends the reading of the command line, by induction on the
arguments left. -/
theorem arg_loop (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) (n : Nat) :
    ∀ d : MachineData, Reading image himg args sp d.regs d.df d.dmem →
      ReadingA Ar Wr M0 args sp d.dmem → NamedA Ar d.dmem d.regs.rbx.toBitVec →
      (1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536) →
      Named args sp d.dmem d.regs.rbx.toBitVec d.regs.rbp.toNat →
      args.length ≤ d.regs.rbp.toNat + n →
      Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩ := by
  induction n with
  | zero =>
    intro d hR hA hNA hg hN hn
    exact arg_run rest image Ow Ar Rd Wr M0 isFile G E d inp himg args sp hR hA hNA hg hN hfile
      fun hlt => absurd hlt (by omega)
  | succ n ih =>
    intro d hR hA hNA hg hN hn
    exact arg_run rest image Ow Ar Rd Wr M0 isFile G E d inp himg args sp hR hA hNA hg hN hfile
      fun _ d' hR' hA' hNA' hg' hi' hN' => ih d' hR' hA' hNA' hg' hN' (by omega)

/-- 0 (`_start`), the kernel's entry: the number of arguments is read; no file, 21 GiB; the argument index 1;
then the loop over the arguments (`arg_loop`). -/
theorem start_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hrsp : d.regs.rsp.toBitVec = sp) (hdf : d.df = false) (hal : sp.toNat % 16 = 0)
    (hstack : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → x ∈ d.dmem)
    (hapart : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → ¬ image x.toNat)
    (htab : himg.KMatches d.dmem)
    (htoff : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → himg.phys x = none)
    (hargs : ArgsAt d.dmem sp args)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 0⟩, inp⟩ := by
  have hb := hargs.1
  have hfs := focus hargs.2.1 (by rw [Int.toBytes_length]; omega)
  have hacc : BlockIn Rd sp 8 := blockIn_of_lt (by omega) fun x hx => G.ar_rd _ (hA.args.cells x (by omega))
  have ea : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.rsp.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 0)) = sp := by
    rw [addr_disp d.regs.rsp 0, hrsp]
    exact BitVec.add_zero _
  rw [← ea] at hfs hacc
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => exact Int.toBytes_length _ _
  case h_acc => tactic => exact hacc
  kstep 3
  tactic =>
  refine .done _ (arg_loop rest image Ow Ar Rd Wr M0 isFile G E inp himg args sp hfile args.length _
    ⟨hrsp, hdf, hal, hstack, hapart, htab, htoff, hargs, size_roundtrip args.length (by omega)⟩ hA ?_ ?_ ?_ ?_)
  · rename_i vb _
    have hb0 : BitVec.setWidth 64 vb = 0#64 := by simp (config := { zetaDelta := true })
    intro hne
    exact absurd hb0 hne
  · show 1 ≤ (21#64 : BitVec 64).toNat ∧ (21#64 : BitVec 64).toNat ≤ 65536
    decide
  · rename_i vb _
    have hb0 : BitVec.setWidth 64 vb = 0#64 := by simp (config := { zetaDelta := true })
    exact Or.inl ⟨hb0, rfl⟩
  · omega

/-- **The reading of the command line, checked**: from the kernel's entry state every run of the checked process ends
with a failure line and the exit status 125, or reaches `_start__parsed` in the state `Parsed`. -/
theorem args_read (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) :
    ArgsRead rest image Ow Ar Rd Wr M0 isFile := by
  rintro himg args ⟨⟨d, pc⟩, inp⟩ hs hA hfile
  have hpc : pc = (Start.code ++ rest).toExecutable.addrOf 0 := hs.pc
  subst hpc
  have hinp : inp = none := hs.input
  subst hinp
  exact start_run rest image Ow Ar Rd Wr M0 isFile G E d none himg args d.regs.rsp.toBitVec rfl hs.df hs.aligned
    hs.stack hs.stackApart hs.tablesIn hs.tablesOff hs.argv hA hfile

end

/-! ## Setup -/

section
variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem) (isFile : ZeroMeans)

def Goes (himg : X86WP.Heap.Heap) : Prop :=
  ∀ (d : MachineData) (f : Input), f.ended = true → isFile f.name → Ready image himg f.bytes d →
    Inv Wr M0 d →
    (∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat) →
    (∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat) →
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 126⟩, some f⟩

/-- 115: after the work region's `os_mmap`. A failure: the failure line. Else the work region's address is
rounded up to 2 MiB, `os_madvise` asks for huge pages, and the state is `Ready`. -/
theorem map_work_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name)
    (hf : Frame image himg d) (hi : Area himg f.bytes d) (hlen : d.regs.rbp.toNat = f.bytes.size)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (m : DataMem) (him : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → x ∈ m)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg m d d.regs.rax.toBitVec (pageUp (d.regs.r13.toNat + 2097152)))
    (hzo : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat → ∀ x : BitVec 64,
      (x - d.regs.rax.toBitVec).toNat < pageUp (d.regs.r13.toNat + 2097152) → Ow x.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 115⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 18446744073709547520#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  by_cases hgt : (18446744073709547520#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact .done _ (die_no_map rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    rename_i _ _ _ _ vw _ _
    have hw' : vw = (2097151#64 + d.regs.rax.toBitVec) - ((2097151#64 + d.regs.rax.toBitVec) &&& 2097151#64) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have zp := hz (by rw [lit_4096] at hgt; exact hgt)
    have zo := hzo (by rw [lit_4096] at hgt; exact hgt)
    have hn := le_pageUp (d.regs.r13.toNat + 2097152)
    have hzo' := zp.ok
    have hq := round_2m d.regs.rax.toBitVec (by omega)
    rw [← hw'] at hq
    have hin : ∀ x : BitVec 64, (x - vw).toNat < d.regs.r13.toNat →
        (x - d.regs.rax.toBitVec).toNat < pageUp (d.regs.r13.toNat + 2097152) :=
      fun x hx => block_in hq.1 (by omega) (by omega) hx
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .madvise _ _ _ (fun h => absurd (show 14#64 = 4#64 from h) (by decide)) ?_ (blockIn_mono G.wr_rd hw) ?_
    · show BlockIn Ow (BitVec.ofNat 64 (BitVec.ofNat 64 vw.toNat).toNat) (pageUp d.regs.r13.toNat)
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [pageUp_whole hi.whole]
      exact blockIn_of_lt (by omega) fun x hx => zo x (hin x hx)
    refine Or.inl ⟨rfl, fun res => ⟨(Start.code ++ rest).toExecutable.addrOf 126, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    refine hk _ f hend hname ⟨hf.keeps image rfl hsp (keeps_storeInt _ _ _), hi.keeps hsp rfl rfl (keeps_storeInt _ _ _),
      hlen, ?_, ?_, ?_, ?_, ?_, ?_⟩ (hI.keeps hsp (keeps_storeInt _ _ _).1) hIn (fun x hx => zo x (hin x hx))
    · intro i hi'
      rw [List.getElem_replicate]
      have hi2 : i < d.regs.r13.toNat := by
        rw [List.length_replicate] at hi'
        exact hi'
      have hx : (vw + BitVec.ofNat 64 i - vw).toNat < d.regs.r13.toNat := by
        rw [sub_add_ofNat (by omega)]
        exact hi2
      exact (getElem?_storeInt_out (by omega) (zp.stack _ (hin _ hx))).trans (zp.zero _ (hin _ hx))
    · show vw.toNat + d.regs.r13.toNat ≤ 2 ^ 64
      omega
    · intro x hx
      show ¬ (x - (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)).toNat < 8
      rw [sub_add_sub]
      exact zp.stack x (hin x hx)
    · exact fun x hx => zp.tables x (hin x hx)
    · exact fun x hx hx' => zp.fresh x (hin x hx') (him x hx)
    · exact fun x hx => zp.apart x (hin x hx)

/-- 106: the input is read to its end: the work region's `os_mmap` (2 MiB more than its length), then
`map_work_run`. -/
theorem work_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name)
    (hf : Frame image himg d) (hi : Area himg f.bytes d) (hlen : d.regs.rbp.toNat = f.bytes.size)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (h13 : d.regs.r13.toNat ≤ 2 ^ 46) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 106⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i v4 _ vs _ v1 _ _
  have h4 : BitVec.setWidth 64 v4 = 0#64 := by simp (config := { zetaDelta := true })
  have h1 : BitVec.setWidth 64 v1 = 0#64 := by simp (config := { zetaDelta := true })
  have hs : vs = 2097152#64 + d.regs.r13.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h13' : d.regs.r13.toBitVec.toNat ≤ 2 ^ 46 := h13
  have hsn : vs.toNat = d.regs.r13.toNat + 2097152 := by
    have e : (2097152#64 : BitVec 64).toNat = 2097152 := rfl
    have e' : d.regs.r13.toNat = d.regs.r13.toBitVec.toNat := rfl
    rw [hs, BitVec.toNat_add, e, e']
    omega
  have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  refine .done _ ?_
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .mmap _ _ _ trivial trivial (blockIn_mono G.wr_rd hw) ?_
  refine ⟨h4, rfl, rfl, h1, ?_, ?_⟩
  · intro res hres
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 115, retAddr_storeInt hf.cell _, ?_⟩
    intro rcx r11 fl z
    exact map_work_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hend hname
      (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
      (hi.keeps hsp rfl rfl (keeps_storeInt _ _ _)) hlen (hI.keeps hsp (keeps_storeInt _ _ _).1) hIn d.dmem
      hi.mapped (fun hn => absurd hres hn) (fun hn => absurd hres hn)
  · intro q hfr0
    have hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
        ((Start.code ++ rest).toExecutable.addrOf 115).toBitVec.toInt) q (pageUp vs.toNat) := hfr0
    have hN : pageUp vs.toNat ≤ 2 ^ 64 := by have := hfr.2.1; omega
    refine ⟨(Start.code ++ rest).toExecutable.addrOf 115,
      retAddr_fresh (bs := List.replicate (pageUp vs.toNat) (0 : UInt8)) _ hf.cell
        (by rw [List.length_replicate]; exact hN)
        (fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi)), ?_⟩
    intro rcx r11 fl z
    have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
      ((Start.code ++ rest).toExecutable.addrOf 115).toBitVec.toInt).trans
      (keeps_fresh (bs := List.replicate (pageUp vs.toNat) (0 : UInt8)) (by rw [List.length_replicate]; exact hN)
        fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi))
    have e : pageUp vs.toNat = pageUp (d.regs.r13.toNat + 2097152) := by rw [hsn]
    refine map_work_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hend hname (hf.keeps image rfl hsp hkeep)
      (hi.keeps hsp rfl rfl hkeep) hlen (hI.keeps hsp hkeep.1) hIn d.dmem hi.mapped (fun _ => ?_)
      (fun _ x hx => fresh_own G (fun y hy => mem_storeInt (hI.mono y hy)) hfr x (by rw [e]; exact hx))
    refine zeroPages_intro image hf (e ▸ hfr) ?_ hsp
    show Mem.storeBytes _ q (List.replicate (pageUp vs.toNat) 0) = _
    rw [e]
    rfl

/-- **The rest of the loop**: from its head (89) with a record of the input that is longer than `n` bytes. -/
def Again (himg : X86WP.Heap.Heap) (n : Nat) : Prop :=
  ∀ (d : MachineData) (f : Input), isFile f.name → Frame image himg d → Area himg f.bytes d →
    Inv Wr M0 d →
    (∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat) →
    d.regs.rbp.toNat = f.bytes.size → d.regs.r14.toBitVec = f.fd → d.regs.r13.toNat ≤ 2 ^ 46 →
    f.bytes.size < d.regs.r13.toNat → n < f.bytes.size →
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩

/-- 96: after `os_read`, which has handed over the bytes `bs` (or has failed). -/
theorem got_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (inp : Option Input) (n : Nat) (hf : Frame image himg d)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hbp : d.regs.rbp.toNat = n)
    (hgot : d.regs.rax.toBitVec.msb = false → ∃ (f : Input) (bs : ByteArray), inp = some f ∧ isFile f.name ∧
      Area himg f.bytes d ∧ d.regs.r14.toBitVec = f.fd ∧ f.bytes.size = n + bs.size ∧ f.ended = bs.isEmpty ∧
      d.regs.rax.toBitVec = BitVec.ofNat 64 bs.size)
    (hagain : Again rest image Ow Ar Rd Wr M0 isFile himg n) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 96⟩, inp⟩ := by
  have hw := hI.slot
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_read rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, bs, rfl, hname, hi, h14, hsz, hend, hax⟩ := hgot (by simpa using hneg)
    have hfits := hi.fits
    have haxn : d.regs.rax.toBitVec.toNat = bs.size := by
      rw [hax, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    sym =>
    kstep
    tactic =>
    refine allS_ite (fun hz => ?_) (fun hz => ?_)
    · have h0 : bs.size = 0 := by
        rw [← haxn, eq_of_beq hz]
        rfl
      exact .done _ (work_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f
        (by rw [hend]; exact beq_iff_eq.mpr h0) hname
        ⟨hf.df, hf.aligned, hf.cell, hf.cellApart, hf.tablesIn, hf.tablesOff⟩
        ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩ (by show d.regs.rbp.toNat = _; omega)
        ⟨hI.slot, hI.mono⟩ hIn h13)
    · have h0 : bs.size ≠ 0 := by
        intro h0
        apply hz
        rw [hax, h0]
        rfl
      sym =>
      kstep
      tactic =>
      rename_i vr _ vc _
      have hvr : vr = d.regs.rax.toBitVec + d.regs.rbp.toBitVec := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hvc : vc = vr - d.regs.r13.toBitVec := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hbp' : d.regs.rbp.toBitVec.toNat = n := hbp
      have h13' : d.regs.r13.toBitVec.toNat ≤ 2 ^ 46 := h13
      have hfits' : f.bytes.size ≤ d.regs.r13.toBitVec.toNat := hfits
      have hsum : vr.toNat = f.bytes.size := by
        rw [hvr, BitVec.toNat_add, haxn, hbp']
        omega
      have hf2 : ∀ (r : Reg64s) (st : StatusFlags), r.rsp = d.regs.rsp →
          Frame image himg { d with regs := r, status := st } := fun r st hr =>
        ⟨hf.df, hr ▸ hf.aligned, hr ▸ hf.cell, hr ▸ hf.cellApart, hf.tablesIn, hr ▸ hf.tablesOff⟩
      refine allS_ite (fun hlt => ?_) (fun _ => ?_)
      · have hlt' : vr.toNat < d.regs.r13.toBitVec.toNat := by
          rw [hvc, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, jb_cond] at hlt
          exact of_decide_eq_true hlt
        exact .done _ (hagain _ f hname (hf2 _ _ rfl) ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩
          ⟨hI.slot, hI.mono⟩ hIn
          hsum h14 h13 (by show _ < d.regs.r13.toBitVec.toNat; omega) (by omega))
      · exact .done _ (die_too_large rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)

/-- 89: one round of the loop: `os_read` into the memory that is still free, then `got_run`. -/
theorem read_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d) (hi : Area himg f.bytes d)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (hlen : d.regs.rbp.toNat = f.bytes.size) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hroom : f.bytes.size < d.regs.r13.toNat) (hagain : Again rest image Ow Ar Rd Wr M0 isFile himg f.bytes.size) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i vs _ vd _ _
  have hvs : vs = d.regs.rbp.toBitVec + d.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hvd : vd = d.regs.r13.toBitVec - d.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen' : d.regs.rbp.toBitVec.toNat = f.bytes.size := hlen
  have h13' : d.regs.r13.toBitVec.toNat ≤ 2 ^ 46 := h13
  have hroom' : f.bytes.size < d.regs.r13.toBitVec.toNat := hroom
  have hok : d.regs.rbx.toBitVec.toNat + d.regs.r13.toBitVec.toNat ≤ 2 ^ 63 := hi.ok
  have hsn : vs.toNat = d.regs.rbx.toBitVec.toNat + f.bytes.size := by
    rw [hvs, BitVec.toNat_add, hlen']
    omega
  have hdn : f.bytes.size + vd.toNat = d.regs.r13.toNat := by
    show _ = d.regs.r13.toBitVec.toNat
    rw [hvd, BitVec.toNat_sub, hlen']
    omega
  have hin : ∀ x : BitVec 64, (x - vs).toNat < vd.toNat → (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat :=
    fun x hx => block_in (by omega) (by omega) (by have := hi.ok; omega) hx
  have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  have hdn' : f.bytes.size + vd.toNat = d.regs.r13.toBitVec.toNat := hdn
  refine .done _ ?_
  refine @sysS_call (host rest) image Ow Ar Rd Wr E .read _ _ _ trivial ?_ (blockIn_mono G.wr_rd hw) ?_
  · show BlockIn Ow vs vd.toNat
    exact blockIn_of_lt (by omega) fun x hx => hIn x (hin x hx)
  refine ⟨f, rfl, h14, (show 0 < vd.toNat by omega), fun x hx => mem_storeInt (hi.mapped x (hin x hx)), ?_⟩
  intro mem hch0
  have hch : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
      ((Start.code ++ rest).toExecutable.addrOf 96).toBitVec.toInt) vs vd.toNat mem := hch0
  have hI' : ∀ (r : Reg64s) (z : RegZmms) (st : StatusFlags) (df : Bool),
      r.rsp.toBitVec = d.regs.rsp.toBitVec →
      Inv Wr M0 { regs := r, zmms := z, status := st, df := df, dmem := mem } := fun r z st df hr =>
    ⟨hr ▸ hI.slot, fun x hx => (hch.1 x).mpr (mem_storeInt (hI.mono x hx))⟩
  refine ⟨fun res hres => ?_, fun got hgl hgot => ?_⟩
  · refine ⟨(Start.code ++ rest).toExecutable.addrOf 96, retAddr_changed image _ hf hi hin hch, ?_⟩
    intro rcx r11 fl z
    exact got_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ _ f.bytes.size (hf.changed image hi hin hch rfl hsp)
      (hI' _ _ _ _ hsp) hIn h13 hlen
      (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h) hagain
  · refine ⟨(Start.code ++ rest).toExecutable.addrOf 96, retAddr_changed image _ hf hi hin hch, ?_⟩
    intro rcx r11 fl z
    exact got_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ _ f.bytes.size (hf.changed image hi hin hch rfl hsp)
      (hI' _ _ _ _ hsp) hIn h13 hlen
      (fun _ => ⟨_, got, rfl, hname, hi.read hsn hdn hgl hch hgot hsp rfl rfl, h14, ByteArray.size_append, rfl, rfl⟩)
      hagain

/-- **The loop ends**: from its head every run ends, by induction on the bytes of the memory that are still free. -/
theorem read_loop (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg) (m : Nat) :
    ∀ (d : MachineData) (f : Input), isFile f.name → Frame image himg d → Area himg f.bytes d →
      Inv Wr M0 d →
      (∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat) →
      d.regs.rbp.toNat = f.bytes.size → d.regs.r14.toBitVec = f.fd → d.regs.r13.toNat ≤ 2 ^ 46 →
      f.bytes.size < d.regs.r13.toNat → 2 ^ 46 ≤ f.bytes.size + m →
      Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 89⟩, some f⟩ := by
  induction m with
  | zero =>
    intro d f _ _ _ _ _ _ _ h13 hroom hm
    omega
  | succ m ih =>
    intro d f hname hf hi hI hIn hlen h14 h13 hroom hm
    exact read_run rest image Ow Ar Rd Wr M0 isFile G E himg hk d f hname hf hi hI hIn hlen h14 h13 hroom
      fun d' f' hname' hf' hi' hI' hIn' hlen' h14' h13' hroom' hlt =>
        ih d' f' hname' hf' hi' hI' hIn' hlen' h14' h13' hroom' (by omega)

/-- 88: `xorl %ebp, %ebp`: no byte is read yet; then the loop. -/
theorem huge_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d) (hi : Area himg f.bytes d)
    (hI : Inv Wr M0 d)
    (hIn : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat)
    (h0 : f.bytes.size = 0) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hpos : 0 < d.regs.r13.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 88⟩, some f⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : BitVec.setWidth 64 v = 0#64 := by simp (config := { zetaDelta := true })
  refine .done _ (read_loop rest image Ow Ar Rd Wr M0 isFile G E himg hk (2 ^ 46) _ f hname
    ⟨hf.df, hf.aligned, hf.cell, hf.cellApart, hf.tablesIn, hf.tablesOff⟩
    ⟨hi.fits, hi.bytes, hi.ok, hi.mapped, hi.stack, hi.tables, hi.whole⟩ ⟨hI.slot, hI.mono⟩ hIn ?_ h14 h13
    (h0 ▸ hpos) (by omega))
  show (BitVec.setWidth 64 v).toNat = f.bytes.size
  rw [hv, h0]
  rfl

/-- 81: after the `os_mmap` for the input. A failure: the failure line. Else the advice to use huge pages,
then `huge_run`. -/
theorem area_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (f : Input) (hname : isFile f.name) (hf : Frame image himg d)
    (hI : Inv Wr M0 d)
    (h0 : f.bytes = .empty) (h14 : d.regs.r14.toBitVec = f.fd) (h13 : d.regs.r13.toNat ≤ 2 ^ 46)
    (hpos : 0 < d.regs.r13.toNat) (hw13 : d.regs.r13.toNat % 4096 = 0) (m : DataMem)
    (hz : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat →
      ZeroPages image himg m d d.regs.rax.toBitVec (pageUp d.regs.r13.toNat))
    (hzo : ¬ 2 ^ 64 - 4096 < d.regs.rax.toNat → ∀ x : BitVec 64,
      (x - d.regs.rax.toBitVec).toNat < pageUp d.regs.r13.toNat → Ow x.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 81⟩, some f⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i v st
  have hv : v = d.regs.rax.toBitVec - 18446744073709547520#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [ja_cond]
  by_cases hgt : (18446744073709547520#64 : BitVec 64).toNat < d.regs.rax.toBitVec.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    exact .done _ (die_no_map rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep
    tactic =>
    have zp := hz (by rw [lit_4096] at hgt; exact hgt)
    have zo := hzo (by rw [lit_4096] at hgt; exact hgt)
    have hzok := zp.ok
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    have ha : Area himg .empty { d with regs := { d.regs with rbx := d.regs.rax } } :=
      area_empty (n := pageUp d.regs.r13.toNat) image (m := m)
        ⟨zp.ok, zp.zero, zp.stack, zp.tables, zp.fresh, zp.apart⟩ (le_pageUp _) hw13
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .madvise _ _ _ (fun h => absurd (show 14#64 = 4#64 from h) (by decide)) ?_ (blockIn_mono G.wr_rd hw) ?_
    · show BlockIn Ow d.regs.rax.toBitVec (pageUp d.regs.r13.toNat)
      exact blockIn_of_lt (by omega) zo
    refine Or.inl ⟨rfl, fun res => ⟨(Start.code ++ rest).toExecutable.addrOf 88, retAddr_storeInt hf.cell _, ?_⟩⟩
    intro rcx r11 fl z
    refine huge_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hname
      (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) ?_
      (hI.keeps hsp (keeps_storeInt _ _ _).1) (fun x hx => zo x (Nat.lt_of_lt_of_le hx (le_pageUp _)))
      (by rw [h0]; rfl) h14 h13 hpos
    rw [h0]
    exact ha.keeps hsp rfl rfl (keeps_storeInt _ _ _)

/-- 69: after `os_openat`. A failure: the failure line. Else the number of GiB times 2^30, and the `os_mmap` of
that many bytes for the input; then `area_run`. -/
theorem open_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (inp : Option Input) (hf : Frame image himg d)
    (hI : Inv Wr M0 d)
    (h12 : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hopen : d.regs.rax.toBitVec.msb = false → ∃ f : Input, inp = some f ∧ isFile f.name ∧
      d.regs.rax.toBitVec = f.fd ∧ f.bytes = .empty) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 69⟩, inp⟩ := by
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_open rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, rfl, hname, hfd, h0⟩ := hopen (by simpa using hneg)
    sym =>
    kstep
    tactic =>
    rename_i v13 _ _ v4 _ v1 _ _
    have h13v : v13 = d.regs.r12.toBitVec <<< 30 := by simp (config := { zetaDelta := true })
    have h4 : BitVec.setWidth 64 v4 = 0#64 := by simp (config := { zetaDelta := true })
    have h1 : BitVec.setWidth 64 v1 = 0#64 := by simp (config := { zetaDelta := true })
    have h12a : 1 ≤ d.regs.r12.toBitVec.toNat := h12.1
    have h12b : d.regs.r12.toBitVec.toNat ≤ 65536 := h12.2
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨S, hS⟩ : ∃ S, d.regs.r12.toBitVec <<< 30 = S := ⟨_, rfl⟩
    clear_value v13
    subst h13v
    rw [hS]
    have h13 : S.toNat = d.regs.r12.toBitVec.toNat * 2 ^ 30 := by
      rw [← hS, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .mmap _ _ _ trivial trivial (blockIn_mono G.wr_rd hw) ?_
    refine ⟨h4, rfl, rfl, h1, ?_, ?_⟩
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 81, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact area_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hname
        (hf.keeps image rfl hsp (keeps_storeInt _ _ _)) (hI.keeps hsp (keeps_storeInt _ _ _).1) h0 hfd
        (by show S.toNat ≤ 2 ^ 46; omega)
        (by show 0 < S.toNat; omega) (by show S.toNat % 4096 = 0; omega) d.dmem (fun hn => absurd hres hn)
        (fun hn => absurd hres hn)
    · intro q hfr0
      have hfr : Fresh image (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
          ((Start.code ++ rest).toExecutable.addrOf 81).toBitVec.toInt) q
          (pageUp S.toNat) := hfr0
      have hN : pageUp S.toNat ≤ 2 ^ 64 := by have := hfr.2.1; omega
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 81,
        retAddr_fresh (bs := List.replicate (pageUp S.toNat) (0 : UInt8)) _ hf.cell
          (by rw [List.length_replicate]; exact hN)
          (fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi)), ?_⟩
      intro rcx r11 fl z
      have hkeep := (keeps_storeInt (d.regs.rsp.toBitVec - 8#64) d.dmem
        ((Start.code ++ rest).toExecutable.addrOf 81).toBitVec.toInt).trans
        (keeps_fresh (bs := List.replicate (pageUp S.toNat) (0 : UInt8))
          (by rw [List.length_replicate]; exact hN)
          fun i hi => hfr.2.2.1 i (by rw [List.length_replicate] at hi; exact hi))
      exact area_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ f hname (hf.keeps image rfl hsp hkeep)
        (hI.keeps hsp hkeep.1) h0 hfd
        (by show S.toNat ≤ 2 ^ 46; omega)
        (by show 0 < S.toNat; omega) (by show S.toNat % 4096 = 0; omega) d.dmem
        (fun _ => zeroPages_intro image hf hfr rfl hsp)
        (fun _ => fresh_own G (fun x hx => mem_storeInt (hI.mono x hx)) hfr)

/-- 62 (`_start__parsed`): no file was named: the failure line. Else `os_openat`, then `open_run`. -/
theorem parsed_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    (himg : X86WP.Heap.Heap) (hk : Goes rest image Ow Ar Rd Wr M0 isFile himg)
    (d : MachineData) (hp : Parsed image isFile himg d)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec) (hI : Inv Wr M0 d) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 62⟩, none⟩ := by
  have hf := hp.toFrame
  obtain ⟨bs, hl, hfc⟩ := hf.cell.focus
  have hw := hI.slot
  have hsp : d.regs.rsp.toBitVec - 8#64 + 8#64 = d.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  sym =>
  kstep
  tactic =>
  rename_i vz _
  have hvz : vz = d.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases h0 : (vz == BitVec.zero 64) = true
  · simp only [h0, ↓reduceIte]
    exact .done _ (die_no_file rest image Ow Ar Rd Wr M0 isFile G E _ _ hf.cell hw)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hnz : d.regs.rbx.toBitVec ≠ 0#64 := fun hz => h0 (by rw [hvz, hz]; rfl)
    obtain ⟨path, hc, hmay, hoff⟩ := hp.name hnz
    sym =>
    kstep
    tactic =>
    refine .done _ ?_
    refine @sysS_call (host rest) image Ow Ar Rd Wr E .openat _ _ _ trivial ?_ (blockIn_mono G.wr_rd hw)
      ⟨rfl, (show (18446744073709551516#64 : BitVec 64).toInt = -100 by decide),
        by simp (config := { zetaDelta := true }), path, hc.storeInt hoff, ?_, ?_⟩
    · intro name hn
      have hn' : CStr (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8
          ((Start.code ++ rest).toExecutable.addrOf 69).toBitVec.toInt) d.regs.rbx.toBitVec name := hn
      obtain rfl : name = path := CStr.unique hn' (hc.storeInt hoff)
      have hb := hc.2.2
      show BlockIn Ar d.regs.rbx.toBitVec (name.length + 1)
      exact blockIn_of_lt (by omega) fun x hx => hNA hnz name hc x (by omega)
    · intro res hres
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 69, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact open_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ _ (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
        (hI.keeps hsp (keeps_storeInt _ _ _).1) hp.gib
        (fun h => by rw [show (back _ res _ rcx r11 fl z).regs.rax.toBitVec = res from rfl, hres] at h; cases h)
    · intro fd hfd
      refine ⟨(Start.code ++ rest).toExecutable.addrOf 69, retAddr_storeInt hf.cell _, ?_⟩
      intro rcx r11 fl z
      exact open_run rest image Ow Ar Rd Wr M0 isFile G E himg hk _ _ (hf.keeps image rfl hsp (keeps_storeInt _ _ _))
        (hI.keeps hsp (keeps_storeInt _ _ _).1) hp.gib
        (fun _ => ⟨_, rfl, hmay, rfl, rfl⟩)

end

/-! ## Calls -/

section
variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem) (isFile : ZeroMeans)

/-- A run of a call of the checker, continued from its end states, is a run of the checked process, when what the call
may read lies in `Rd` and what it may write lies in `Wr`. -/
theorem sysS_checked {image Ow Ar Rd Wr : Nat → Prop} (E : @OsEntries (host rest)) {Rd' Wr' : Nat → Prop}
    {Ex : Std.Rco Int64 → Prop} {Q : MachineState → Prop} {s : MachineState} {inp : Option Input}
    {post : Proc → Prop} (h : Eventually (V2.step1P Rd' Wr' Ex (@Host.exe (host rest))) Q s)
    (hR : ∀ x, Rd' x → Rd x) (hW : ∀ x, Wr' x → Wr x)
    (hQ : ∀ m, Q m → Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) post ⟨m, inp⟩) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) post ⟨s, inp⟩ :=
  @sysS_of_checked (host rest) image Ow Ar Rd Wr E Rd' Wr' Ex Q s inp post hR hW h hQ

open X86WP.Heap in
/-- 143: the call of `cl_fold`, then the answer. -/
theorem fold_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) {code ro : Program}
    {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (himgset : ∀ x : Nat, @V2.ImageSet (host rest) code ro k0 k1 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hfold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl (fun a c => c = ACCEPT → isFile.good a.b) code ro (host rest)) code ro
      k0 k1)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hP : P ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hS : FoldingS image Ow Wr M0 himg f.bytes w d) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 143⟩, some f⟩ := by
  have hfo := hS.fo
  have hw := hS.inv.slot
  obtain ⟨bs, hl, hf⟩ := hfo.cell.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by have := hfo.workOk; omega
  refine sysS_checked rest E
    (hfold ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w X86WP.Heap.emp
      ((Start.code ++ rest).toExecutable.addrOf 150) _ hP hfo.wlen ⟨?_, hfo.df, ?_⟩
      ⟨rfl, hfo.inLen, rfl, rfl, hfo.inOk, hfo.workOk, Nat.zero_le _⟩ ?_) ?_ ?_ ?_
  · show (d.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    have := hfo.aligned
    bv_omega
  · obtain ⟨h, hh, hkm, hcells⟩ := @satisfies_callPreFold (host rest) code ro k0 k1
      ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w himg d.dmem hI hfo.tablesIn hfo.work
      hfo.wlen hwo hfo.workTables
    refine call_mem _ hfo.cell (satisfies_without hh hkm fun x hx => ?_)
    apply Classical.byContradiction
    intro hne
    rcases hcells x hne with h2 | h3
    · exact hfo.workStack x h2 hx
    · exact h3 (hfo.tablesOff x hx)
  · intro x hx hcs
    have himg' := himage x hcs
    rcases hx with hw | hs
    · exact not_image_of_inBlock image hwo hfo.workApart hw himg'
    · refine not_image_of_inBlock image (n := 8) (by omega) (fun y hy => hfo.cellApart y ?_) hs himg'
      have e : d.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 STACK_ROOM = d.regs.rsp.toBitVec - 8#64 := by
        simp [STACK_ROOM]
      rw [← e]
      exact hy
  ·
    intro x hx
    rcases hx with hx | hx
    · exact G.wr_rd _ (writeSet_in G.ow_wr hwo hS.wk hw x hx)
    · exact G.im_rd _ (himgset x hx)
  ·
    exact writeSet_in G.ow_wr hwo hS.wk hw
  · rintro ⟨s, pc⟩ ⟨hpc, hret, hkept, h4, hclaim⟩
    dsimp only at hpc
    subst hpc
    refine answer_run rest image Ow Ar Rd Wr M0 isFile G E s _ ?_ ?_
      fun h0 => ⟨f, rfl, hend, hname, hclaim (BitVec.eq_of_toNat_eq h0)⟩
    · rw [hret.1]
      show Cell s.dmem (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)
      rw [sub_add_sub]
      intro i hi
      exact (hkept _).mpr (mem_storeInt (hfo.cell i hi))
    · rw [hret.1]
      show BlockIn Wr (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64) 8
      exact slot_back hw

/-- 141: after the `os_madvise` that gives the input's pages back. A failure: the failure line. Else
`fold_run`. -/
theorem after_give_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    {code ro : Program} {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (himgset : ∀ x : Nat, @V2.ImageSet (host rest) code ro k0 k1 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hfold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl (fun a c => c = ACCEPT → isFile.good a.b) code ro (host rest)) code ro
      k0 k1)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hP : P ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hS : FoldingS image Ow Wr M0 himg f.bytes w d) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 141⟩, some f⟩ := by
  have hfo := hS.fo
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_give_back rest image Ow Ar Rd Wr M0 isFile G E _ _ hfo.cell hS.inv.slot)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (fold_run rest image Ow Ar Rd Wr M0 isFile G E himage himgset hfold _ f hend hname himg w hI hP
      ⟨hfo.congr image rfl rfl rfl, ⟨hS.inv.slot, hS.inv.mono⟩, hS.wk⟩)

open X86WP.Heap in
/-- 126: the state is `Ready`: the call of `cl_parse`. Its answer 0: the failure line. Another answer than 4:
that answer. The answer 4: the memory for the input is given back, then `after_give_run`. -/
theorem ready_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) {code ro : Program}
    {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (himgset : ∀ x : Nat, @V2.ImageSet (host rest) code ro k0 k1 x → image x)
    (htwo : Strong.TwoStepG (fun a c => c = ACCEPT → isFile.good a.b) code ro) (h64 : System.Platform.numBits = 64) (himg : X86WP.Heap.Heap)
    (hI : (@textImage (host rest) code ro k0 k1).holds himg) : Goes rest image Ow Ar Rd Wr M0 isFile himg := by
  intro d f hend hname hr hInv hIn hWk
  letI : Host := host rest
  obtain ⟨P, hparse, hfold⟩ := htwo h64 k0 k1 hcode hro
  obtain ⟨bs, hl, hf⟩ := hr.cell.focus
  have hw := hInv.slot
  have hfits := hr.fits
  have hok := hr.ok
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hio : f.bytes.size ≤ 2 ^ 64 := by omega
  have hio' : d.regs.rbx.toBitVec.toNat + f.bytes.size ≤ 2 ^ 64 := by omega
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by omega
  have hin : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < f.bytes.size →
      (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat := fun x hx => Nat.lt_of_lt_of_le hx hfits
  refine sysS_checked rest E
    (hparse ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ X86WP.Heap.emp
      ((Start.code ++ rest).toExecutable.addrOf 133) _ ⟨?_, hr.df, ?_⟩
      ⟨rfl, hr.inLen, rfl, rfl, hio', hr.workOk, Nat.zero_le _⟩ ?_) ?_ ?_ ?_
  · show (d.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    have := hr.aligned
    bv_omega
  · obtain ⟨h, hh, hkm, hcells⟩ := @satisfies_callPre (host rest) code ro k0 k1
      ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ himg d.dmem hI hr.tablesIn hr.bytes hr.work
      hio hwo (fun x hx => hr.workIn x (hin x hx)) (fun x hx => hr.tables x (hin x hx)) hr.workTables
    refine call_mem _ hr.cell (satisfies_without hh hkm fun x hx => ?_)
    apply Classical.byContradiction
    intro hne
    rcases hcells x hne with h1 | h2 | h3
    · exact hr.stack x (hin x h1) hx
    · exact hr.workStack x h2 hx
    · exact h3 (hr.tablesOff x hx)
  · intro x hx hcs
    have himg' := himage x hcs
    rcases hx with hw | hs
    · exact not_image_of_inBlock image hwo hr.workApart hw himg'
    · refine not_image_of_inBlock image (n := 8) (by omega) (fun y hy => hr.cellApart y ?_) hs himg'
      have e : d.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 STACK_ROOM = d.regs.rsp.toBitVec - 8#64 := by
        simp [STACK_ROOM]
      rw [← e]
      exact hy
  ·
    intro x hx
    rcases hx with hx | hx | hx
    · exact G.wr_rd _ (writeSet_in G.ow_wr hwo hWk hw x hx)
    · exact G.wr_rd _ (G.ow_wr _ (inBlock_in hio (fun y hy => hIn y (hin y hy)) hx))
    · exact G.im_rd _ (himgset x hx)
  ·
    exact writeSet_in G.ow_wr hwo hWk hw
  · rintro ⟨s, pc⟩ ⟨hpc, ⟨w, hwl, hret, hP⟩, hkept, h1, h4⟩
    dsimp only at hpc hwl hret hP hkept h1 h4
    subst hpc
    have ersp : s.regs.rsp.toBitVec = d.regs.rsp.toBitVec := by
      rw [hret.1]
      exact BitVec.sub_add_cancel _ _
    obtain ⟨ebx, ebp, e12, e13, -, -⟩ := hret.2.2.1
    have ebx' : s.regs.rbx = d.regs.rbx := ebx
    have ebp' : s.regs.rbp = d.regs.rbp := ebp
    have e12' : s.regs.r12 = d.regs.r12 := e12
    have e13' : s.regs.r13 = d.regs.r13 := e13
    obtain ⟨hwk, htab⟩ := @parse_ret_facts (host rest) code ro k0 k1 _ w himg _ _ s hI (by rw [hwl]; exact hwo) hret
    have hfo : Folding image himg f.bytes w s := by
      refine ⟨⟨hret.2.1, ersp ▸ hr.aligned, ?_, ?_, htab, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ersp]
        exact fun i hi => (hkept _).mpr (mem_storeInt (hr.cell i hi))
      · rw [ersp]
        exact hr.cellApart
      · rw [ersp]
        exact hr.tablesOff
      · rw [ebp']
        exact hr.inLen
      · rw [ebx']
        exact hio'
      · rw [e13']
        exact hwl
      · rw [e12']
        exact hwk
      · rw [e12', e13']
        exact hr.workOk
      · rw [e12', e13', ersp]
        exact hr.workStack
      · rw [e12', e13']
        exact hr.workTables
      · rw [e12', e13']
        exact hr.workApart
    have hInvS : Inv Wr M0 s :=
      ⟨by rw [ersp]; exact hw, fun x hx => (hkept x).mpr (mem_storeInt (hInv.mono x hx))⟩
    have hws := hInvS.slot
    have hInS : ∀ x : BitVec 64, (x - s.regs.rbx.toBitVec).toNat < s.regs.r13.toNat → Ow x.toNat := by
      rw [ebx', e13']
      exact hIn
    have hWkS : ∀ x : BitVec 64, (x - s.regs.r12.toBitVec).toNat < s.regs.r13.toNat → Ow x.toNat := by
      rw [e12', e13']
      exact hWk
    obtain ⟨bs', hl', hf'⟩ := hfo.cell.focus
    apply sysS_run rest E
    sym =>
    kstep
    tactic =>
    rename_i vt _
    have hvt : vt = s.regs.rax.toBitVec := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    by_cases h0 : s.regs.rax.toBitVec = 0#64
    · have hz0 : (vt == BitVec.zero 64) = true := by
        rw [hvt, h0]
        rfl
      simp only [hz0, ↓reduceIte]
      exact .done _ (die_parse_accept rest image Ow Ar Rd Wr M0 isFile G E _ _ hfo.cell hws)
    · have hz0 : (vt == BitVec.zero 64) = false := by
        rw [hvt]
        exact beq_eq_false_iff_ne.mpr h0
      simp only [hz0, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep
      tactic =>
      rename_i vc stc
      have hvc : vc = s.regs.rax.toBitVec - 4#64 := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      by_cases h4eq : s.regs.rax.toBitVec = 4#64
      · have hz4 : (!(vc == BitVec.zero 64)) = false := by
          rw [hvc, h4eq]
          rfl
        simp only [hz4, Bool.false_eq_true, ↓reduceIte]
        have hPw := hP h4eq
        have hPw' : P ⟨s.regs.rbx.toBitVec, f.bytes, s.regs.r12.toBitVec, s.regs.r13.toNat⟩ w := by
          rw [ebx', e12', e13']
          exact hPw
        sym =>
        kstep
        tactic =>
        refine .done _ ?_
        have hwhole : s.regs.r13.toNat % 4096 = 0 := by rw [e13']; exact hr.whole
        refine @sysS_call (host rest) image Ow Ar Rd Wr E .madvise _ _ _ (fun _ x hx =>
          mem_storeInt ((hkept x).mpr (mem_storeInt (hr.mapped x (by
            rw [← ebx', ← e13', ← pageUp_whole hwhole]; exact hx))))) ?_ (blockIn_mono G.wr_rd hws) ?_
        · show BlockIn Ow s.regs.rbx.toBitVec (pageUp s.regs.r13.toNat)
          rw [pageUp_whole hwhole]
          exact blockIn_of_lt (by rw [e13']; exact hwo) hInS
        refine Or.inr ⟨rfl, ?_⟩
        intro res mem hg0
        have hgp : ChangedIn (Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8
            ((Start.code ++ rest).toExecutable.addrOf 141).toBitVec.toInt) s.regs.rbx.toBitVec
            (pageUp s.regs.r13.toNat) mem := hg0
        have hg := (pageUp_whole hwhole) ▸ hgp
        have hcellOut : ∀ i, i < 8 →
            ¬ (s.regs.rsp.toBitVec - 8#64 + BitVec.ofNat 64 i - s.regs.rbx.toBitVec).toNat < s.regs.r13.toNat := by
          intro i hi hx
          rw [e13', ebx', ersp] at hx
          exact hr.stack _ hx (by rw [sub_add_ofNat (by omega)]; exact hi)
        refine ⟨(Start.code ++ rest).toExecutable.addrOf 141,
          retAddr_agree _ hfo.cell (fun i hi => hg.2 _ (hcellOut i hi)), ?_⟩
        intro rcx r11 fl z
        have hsp : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        refine after_give_run rest image Ow Ar Rd Wr M0 isFile G E himage himgset hfold _ f hend hname himg w hI hPw'
          ⟨hfo.given image (n := s.regs.r13.toNat)
            (v := ((Start.code ++ rest).toExecutable.addrOf 141).toBitVec.toInt) rfl
            ⟨hsp, rfl, rfl, rfl, rfl⟩ hg ?_ ?_,
            hInvS.keeps hsp (fun x hx => (hgp.1 x).mpr (mem_storeInt hx)), hWkS⟩
        · rw [ebx', e13']
          exact hr.tables
        · rw [ebx', e12', e13']
          exact hr.workIn
      · have hz4 : (!(vc == BitVec.zero 64)) = true := by
          rw [hvc, Bool.not_eq_true', beq_eq_false_iff_ne]
          intro he
          apply h4eq
          have he' : s.regs.rax.toBitVec - 4#64 = 0#64 := he
          bv_omega
        simp only [hz4, ↓reduceIte]
        exact .done _ (answer_run rest image Ow Ar Rd Wr M0 isFile G E _ _ hfo.cell hws
          fun hn => absurd (h0 (BitVec.eq_of_toNat_eq hn)) id)

end

/-! ## Whole -/

section
variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem)

/-- **From the kernel's entry state with the command line `args` every run of the checked process ends at
`os_exit`.** -/
theorem start_safe {good : ByteArray → Prop} (G : Sets (host rest) image Ow Ar Rd Wr M0)
    (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (himgset : ∀ x : Nat, @V2.ImageSet (host rest) code ro k0 k1 x → image x)
    (htwo : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro) (h64 : System.Platform.numBits = 64)
    (himg : X86WP.Heap.Heap) (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (p : Proc) (args : List (List UInt8)) (hs : StartState rest image himg args p)
    (hA : ReadingA Ar Wr M0 args p.m.data.regs.rsp.toBitVec p.m.data.dmem) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr)
      (@Ended (host rest) ⟨fun name => fileArg (args.drop 1) = some name, good⟩) p := by
  refine eventually_trans _ _ _ _
    (args_read rest image Ow Ar Rd Wr M0 ⟨fun name => fileArg (args.drop 1) = some name, good⟩ G E himg args p hs hA
      fun _ h => h) ?_
  rintro ⟨⟨d, pc⟩, inp⟩ (h | ⟨hpc, hin, hp, hNA, hInv⟩)
  · exact .done _ h
  · dsimp only at hpc hin hp hNA hInv
    subst hpc hin
    exact parsed_run rest image Ow Ar Rd Wr M0 _ G E himg
      (ready_run rest image Ow Ar Rd Wr M0 _ G E hcode hro himage himgset htwo h64 himg hI) d hp hNA hInv

end

end ConLecheX86.Start.Safe.Strict
