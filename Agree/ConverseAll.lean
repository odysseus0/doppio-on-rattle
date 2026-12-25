module

public import Agree.ConverseMeasured
public import Agree.ConverseSweep
public import Agree.Reads

/-!
# Both ways, for every instruction of Doppio's binary

`covers_operation` says that Kraken's model allows whatever Rattle's model does. The files `Agree/Converse*` ask the
converse. Together, from states that agree, where Kraken's model says something at all (`Agrees`):

| instructions | processors on which both models allow the same outcomes |
|---|---|
| all but those below (`attains_definite`, `attains_jcc`) | every one |
| logic, `test`, shifts, `mul`, `imul`, `div` | known only from the manual, Intel or AMD (`attains_operation`) |
| `bsr` | known only from the manual, AMD (`attains_bsr`) |

So on an AMD processor known only from the manual the models agree on every instruction of the binary
(`agrees_binary`), and there is such a machine (`amdHost_valid`). Elsewhere Kraken's model allows more:

* On Intel's processors `bsr` does not set CF, AF, SF or OF if they were clear (`bsr_looser_intel`, `bsr_not_attained`).
* On a processor that Rattle's model lists by name, an undefined flag has one value, the processor's own
  (`af_looser_measured`, `bsr_looser_measured`, `test_not_attained`).
* `ret` to an address that is not canonical faults (`ret_differs`).

Kraken's model says nothing where an operand is outside its memory or a division has no quotient; Rattle's model has a
fault there. `syscall` is outside Kraken's model.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData RegOrMem Operand Operation)
open Doppio (noLabels binary)
open Doppio.Bytes (Decoded Section)
open Doppio.Bytes.Binary (startText text)
open Decode (Boundary translate)

variable {w : Width} {p : Std.Rco Int64} {op : Operation w} {i : Instr} {s : WpEnv}

/-! ## The processors -/

/-- The processor may give each undefined flag either value. -/
structure Loose (s : WpEnv) : Prop where
  logic : Frees s .logic
  shifts : (Frees s .shl ∧ Frees s .shr ∧ Frees s .sar) ∧
    (s.config.cfg.profile .sarFreesOverflow).admits true
  mul : Frees s .mul
  imul : Frees s .imul
  div : Frees s .div
  bsr : Frees s .bsr

/-- What a vendor's manual leaves open, a processor known only from the manual may do. -/
theorem admits_of_manual (valid : s.config.cfg.Valid .manual) {d : Choice} {b : Bool}
    (open' : ∀ v : Vendor, (v.profile d).admits b) : (s.config.cfg.profile d).admits b :=
  valid.profileCovers 0 d b (open' _)

/-- **Every processor known only from the manual**, Intel's and AMD's. -/
theorem loose_of_manual (valid : s.config.cfg.Valid .manual) : Loose s := by
  constructor
  case shifts =>
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> exact admits_of_manual valid fun v => by cases v <;> decide
  all_goals exact admits_of_manual valid fun v => by cases v <;> decide

/-- An AMD machine known only from the manual, whose profile has no more than its processors show. -/
structure AmdByManual (s : WpEnv) : Prop where
  exact' : s.config.cfg.Exact .manual
  amd : ∀ i, (s.config.cfg.cpu i).vendor = .amd
  mine : ∃ i, s.env.cpu = s.config.cfg.cpu i

theorem AmdByManual.scans (h : AmdByManual s) : ScansAsAmd s where
  amd := by obtain ⟨i, e⟩ := h.mine; rw [e]; exact h.amd i
  keeps := h.exact'.valid.profileCovers 0 _ _ (by
    show ((s.config.cfg.cpu 0).vendor.profile _).admits false
    rw [h.amd 0]; decide)
  frees := (loose_of_manual h.exact'.valid).bsr

/-- Such a machine: one AMD processor, held to the manual alone. -/
def amdHost : Linux.Host :=
  let h := plainHost 0 (.measured .zen4)
  { h with cfg := { h.cfg with profile := Vendor.amd.profile } }

theorem amdHost_valid : amdHost.Valid .manual ∧ amdHost.cfg.Exact .manual ∧
    ∀ i, (amdHost.cfg.cpu i).vendor = .amd := by
  have v := plain_valid (c := 0) (e := .measured .zen4) (by decide)
  have c := v.config.config
  have cfg : amdHost.cfg.Valid .manual :=
    { c with
      profileCovers := fun _ _ _ => id
      resultFixed := fun _ _ _ _ _ known => nomatch known
      fits := fun _ => rfl }
  exact ⟨{ v with config := { v.config with config := cfg } }, ⟨cfg, fun _ _ h => ⟨0, h⟩⟩, fun _ => rfl⟩

/-- The states that the theorems speak of exist: user code on that machine, about to run `bsr` (`bsr_state`). -/
theorem amdHost_state (p : Std.Rco Int64) :
    let s := bsrEnv amdHost.config p.upper.toBitVec
    AmdByManual s ∧ ∃ r x, At s (fun _ => True) (fun _ => True) p r x bsrKraken r x ∧ x.delayed = false :=
  ⟨⟨amdHost_valid.2.1, amdHost_valid.2.2, 0, rfl⟩, _, _, bsr_state amdHost.config p, rfl⟩

/-! ## The converse for all operations -/

/-- What the state must satisfy: `ret` finds an address below 2^47 on the stack. -/
def Returns : {w : Width} → Operation w → MachineData → Prop
  | _, .ret, k => ReturnsLow k
  | _, _, _ => True

def isBsr : {w : Width} → Operation w → Bool
  | _, .bsr .. => true
  | _, _ => false

section
local instance : Labels := noLabels

theorem fits_of_returns {k : MachineData} (other : isBsr op = false) (h : Returns op k) : Fits p op k := by
  cases op
  case bsr => cases other
  case ret => exact h
  all_goals trivial

theorem imul_eq {d : Option (RegOrMem w)} {l : RegOrMem w} {o : Operand w} (wide : w = .W32 ∨ w = .W64)
    (a : plainRegMem l = true) (a' : plainOperand o = true) : imulInstr p d l o = Decode.imul d l o := by
  rcases wide with rfl | rfl <;> cases o with
  | regOrMem o =>
    cases d with
    | some d => cases d with
      | reg g => cases g; rfl
      | mem => rfl
    | none => cases l with
      | reg g => cases g; simp only [imulInstr, Decode.imul, regMem_eq (p := p) (o := o) a']
      | mem => rfl
  | imm v =>
    cases d with
    | some d => cases d with
      | reg g =>
        cases g
        simp only [imulInstr, Decode.imul, regMem_eq (p := p) a, constant_eq (p := p) (c := v) a']
      | mem => rfl
    | none => cases l with
      | reg g => cases g; rfl
      | mem => rfl

/-- **The converse for every operation of the binary.** Rattle's model allows each outcome that Kraken's model allows,
on every processor known only from its manual; for `bsr` it must be AMD's. -/
theorem attains_operation (t : Decode.operation op = some i) (a : acceptsOperation p.upper op = true)
    (wide : wideOperation op = true) :
    Attains (fun s => Loose s ∧ (isBsr op = true → ScansAsAmd s)) (Returns op) p op i := by
  have two {d : RegOrMem w} {o : Operand w} (a : (plainRegMem d && plainOperand o) = true) :
      plainRegMem d = true ∧ plainOperand o = true := by simpa using a
  have alu {op' : AluOp} {d : RegOrMem w} {o : Operand w} (logic : op' ≠ .add ∧ op' ≠ .sub)
      (t : Decode.alu op' d o = some i) (a : (plainRegMem d && plainOperand o) = true) :
      Attains (Frees · .logic) (fun _ => True) p (aluOp op' d o) i := by
    have ⟨a, a'⟩ := two a
    unfold Decode.alu at t
    rw [updates_eq (p := p) a a'] at t
    obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 t
    exact attains_logic e (fine a) (fineSource a') logic
  have shift {op' : PlainShift} {g : Kraken.X64.Reg w} {c : Kraken.X64.ShiftCountExpr}
      (wide : w = .W32 ∨ w = .W64) (t : Decode.shift op'.op (.reg g) c = some i) (a : plainCount c = true) :
      Attains (fun s => (Frees s .shl ∧ Frees s .shr ∧ Frees s .sar) ∧
        (s.config.cfg.profile .sarFreesOverflow).admits true) (fun _ => True) p (shiftOp op' (.reg g) c) i := by
    unfold Decode.shift at t
    rw [shiftCount_eq (p := p) a] at t
    cases t
    exact attains_shift wide
  cases known : definite op with
  | true =>
    refine (attains_definite (on := fun _ => True) t a known).weaken (fun _ _ => trivial) fun k => fits_of_returns ?_
    cases op <;> first | rfl | exact absurd known fun no : false = true => nomatch no
  | false =>
    cases op
    case and => exact (alu (op' := .and) (by simp) t a).weaken (fun _ h => h.1.logic) fun _ _ => trivial
    case or => exact (alu (op' := .or) (by simp) t a).weaken (fun _ h => h.1.logic) fun _ _ => trivial
    case xor => exact (alu (op' := .xor) (by simp) t a).weaken (fun _ h => h.1.logic) fun _ _ => trivial
    case test d o =>
      have ⟨a, a'⟩ := two a
      obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 t
      rw [regMem_eq (p := p) a]
      exact (attains_test ((regImm_eq a').symm.trans e) (fine a)).weaken (fun _ h => h.1.logic) fun _ _ => trivial
    case bsr g o =>
      have a : plainRegMem o = true := by
        cases w <;> cases o <;> first | exact a | cases a
      exact (attains_bsr ((bsr_eq a).symm.trans t) (fine a)).weaken (fun _ h => h.2 rfl) fun _ _ => trivial
    case mul o =>
      cases w <;> first
        | cases a
        | (cases t; rw [regMem_eq (p := p) a]
           exact (attains_mul rfl (fine a)).weaken (fun _ h => h.1.mul) fun _ _ => trivial)
    case div o =>
      cases w <;> first
        | cases a
        | (cases t; rw [regMem_eq (p := p) a]
           exact (attains_div rfl (fine a)).weaken (fun _ h => h.1.div) fun _ _ => trivial)
    case imul d l o =>
      have wide : w = .W32 ∨ w = .W64 := by cases w <;> first | cases a | simp
      have a : (plainRegMem l && plainOperand o) = true := by cases w <;> first | cases a | exact a
      have ⟨a, a'⟩ := two a
      exact (attains_imul ((imul_eq wide a a').trans t) (fine a) (fineSource a')).weaken (fun _ h => h.1.imul)
        fun _ _ => trivial
    case shl d c =>
      cases d with
      | mem => cases a
      | reg g =>
        have size : w = .W32 ∨ w = .W64 := by cases w <;> first | exact .inl rfl | exact .inr rfl | cases wide
        exact (shift (op' := .shl) size t a).weaken (fun _ h => h.1.shifts) fun _ _ => trivial
    case shr d c =>
      cases d with
      | mem => cases a
      | reg g =>
        have size : w = .W32 ∨ w = .W64 := by cases w <;> first | exact .inl rfl | exact .inr rfl | cases wide
        exact (shift (op' := .shr) size t a).weaken (fun _ h => h.1.shifts) fun _ _ => trivial
    case sar d c =>
      cases d with
      | mem => cases a
      | reg g =>
        have size : w = .W32 ∨ w = .W64 := by cases w <;> first | exact .inl rfl | exact .inr rfl | cases wide
        exact (shift (op' := .sar) size t a).weaken (fun _ h => h.1.shifts) fun _ _ => trivial
    case xchg d g =>
      cases d with
      | mem => cases a
      | reg => exact absurd known fun no : true = false => nomatch no
    case bswap g => cases w <;> first | exact absurd known fun no : true = false => nomatch no | cases g <;> cases t
    case jmp c | call c =>
      cases c <;> first | exact absurd known fun no : true = false => nomatch no | cases w <;> cases t
    all_goals first | exact absurd known fun no : true = false => nomatch no | cases t

/-! ## Both ways -/

/-- **The two models allow the same outcomes** of an instruction, on the processors `on` and from the states `pre`.
Rattle's model starts in a state that agrees with Kraken's state `k` (`At`), and Kraken's model says something there
(`Allows`): operands are in its memory, and a division has a quotient. Then

* every way through Rattle's instruction ends in a state that agrees with an outcome of Kraken's model, or in a fault
  that `s.onFault` accepts: a page fault on a mapped page, after which the instruction runs again;
* for every outcome of Kraken's model there is a way through Rattle's instruction to a state that agrees with it. -/
def Agrees [Labels] (on : WpEnv → Prop) (pre : MachineData → Prop) (p : Std.Rco Int64) (op : Operation w)
    (i : Instr) : Prop :=
  ∀ (s : WpEnv) (late : Flags → Prop) (W : BitVec 64 → Prop) (k : MachineData) (r : Regs) (x : InstrState),
    on s → pre k → At s late W p r x k r x → (∀ f, LeftBehind op r.flags f → late f) → x.delayed = false →
    Allows W (fun _ => True) (outcomes op p k) →
    s.Runs i.dispatch r x (fun _ r' y => Ends s W (Leaves (outcomes op p k)) r x r' y) ∧
    ∀ m, Leaves (outcomes op p k) m → Can s i.dispatch r x fun _ r' y => Ends s W (· = m) r x r' y

theorem Agrees.of [Labels] {on : WpEnv → Prop} {pre : MachineData → Prop} (cover : CoversWhen pre p op i)
    (attain : Attains on pre p op i) : Agrees on pre p op i :=
  fun s late W k r x here ok same behind calm says =>
    ⟨cover s late W _ k r x ok same behind (says.only fun _ left => left),
      attain s late W k r x here ok same calm says⟩

/-- **The answer for a processor known only from the manual**: for each operation of Doppio's binary the models allow
the same outcomes, for `bsr` on AMD's processors only. -/
theorem agrees_operation (t : Decode.operation op = some i) (a : acceptsOperation p.upper op = true)
    (wide : wideOperation op = true) :
    Agrees (fun s => s.config.cfg.Valid .manual ∧ (isBsr op = true → AmdByManual s)) (Returns op) p op i := by
  have attain := (attains_operation t a wide).weaken
    (on' := fun s => s.config.cfg.Valid .manual ∧ (isBsr op = true → AmdByManual s))
    (fun s h => ⟨loose_of_manual h.1, fun b => (h.2 b).scans⟩) fun _ => id
  cases b : isBsr op with
  | false =>
    rw [b] at attain
    exact .of (fun s late W post k r x ok => covers_operation t a s late W post k r x (fits_of_returns b ok)) attain
  | true =>
    cases op <;> try exact absurd b fun no : false = true => nomatch no
    rename_i g o
    have a : plainRegMem o = true := by
      cases w <;> cases o <;> first | exact a | cases a
    intro s late W k r x here ok same behind calm says
    have amd := here.2 rfl
    exact ⟨covers_bsr_on ((bsr_eq a).symm.trans t) (fine a) s late W _ k r x (amd_keeps amd.exact' amd.amd) same
      behind (says.only fun _ left => left), attain s late W k r x (b ▸ here) ok same calm says⟩

end

/-! ## Doppio's binary -/

/-- Every label is `distance` bytes after `next`. -/
@[instance_reducible] def labelAt (next distance : Int64) : Labels := ⟨fun _ => some (next + distance)⟩

/-- The two models allow the same outcomes of the instruction `d` that Doppio's decoder reads and of `i`, Rattle's
syntax for it. Doppio's decoder gives a conditional jump with its distance, so the jump goes to a label that is there.
Kraken's model does not have `syscall`. -/
def AgreesDecoded (on : WpEnv → Prop) (p : Std.Rco Int64) : Decoded → Instr → Prop
  | .syscall, i => i = .far .syscall
  | .jcc cc distance, i =>
    letI := labelAt p.upper distance
    ∀ l, Agrees on (fun _ => True) p (w := .W64) (.jcc cc l) i
  | .instr (.regular .W64 _ op), i => letI := noLabels; Agrees on (Returns op) p op i
  | .instr _, _ => False

def scansBits : Decoded → Bool
  | .instr (.regular _ _ op) => isBsr op
  | _ => false

/-- **On a processor known only from the manual, the two models allow the same outcomes for every instruction of
Doppio's binary** (`Starts`: one that begins there), but for `bsr` on Intel's processors, and for the 6 system calls,
which Kraken's model does not have. -/
theorem agrees_binary {pc next : Int64} {d : Decoded} (start : Starts pc) (e : binary.fetch pc = some (d, next)) :
    ∃ i, translate d = some i ∧
      AgreesDecoded (fun s => s.config.cfg.Valid .manual ∧ (scansBits d = true → AmdByManual s)) ⟨pc, next⟩ d i := by
  have one {s : Section} (which : s = startText ∨ s = text)
      (agrees : ∀ {o}, Boundary s o → o < s.size → Decode.AgreeAt s o) (wide : Decode.Wide s 0 s.size)
      (start : StartsIn s pc) : ∃ i, translate d = some i ∧ wideShift d = true := by
    obtain ⟨o, boundary, lt, rfl⟩ := start
    obtain ⟨n, dec, -, -⟩ := fetch_at which lt e
    obtain ⟨d', n', i, dec', same, -⟩ := agrees boundary lt
    obtain ⟨d'', n'', dec'', ok⟩ := wide.all boundary lt
    rw [dec] at dec' dec''
    cases dec'
    cases dec''
    exact ⟨i, same, ok⟩
  have ⟨i, same, wide⟩ : ∃ i, translate d = some i ∧ wideShift d = true := by
    rcases start with start | start
    · exact one (.inl rfl) Decode.startText_agrees Decode.startText_wide start
    · exact one (.inr rfl) Decode.text_agrees Decode.text_wide start
  have ok := start.accepts e
  refine ⟨i, same, ?_⟩
  cases d with
  | syscall => cases same; rfl
  | jcc cc distance =>
    letI := labelAt next distance
    intro l
    have low : Low (Kraken.label! l).toBitVec := low_of_reaches ok
    have back : Agree.distance (p := ⟨pc, next⟩) l = distance.toBitVec :=
      congrArg Int64.toBitVec (show next + distance - next = distance by rw [Int64.add_comm, Int64.add_sub_cancel])
    cases same
    have cover := covers_jcc (w := .W64) (p := ⟨pc, next⟩) (cc := cc) low
    have attain := fun on => attains_jcc (on := on) (w := .W64) (p := ⟨pc, next⟩) (cc := cc) low
    rw [back] at cover attain
    exact .of (cover.when _) (attain _)
  | instr i' =>
    cases i' with
    | avx => cases ok
    | regular size w op =>
      cases size with
      | W64 => exact agrees_operation (p := ⟨pc, next⟩) same ok wide
      | _ => cases ok

/-! ## Where Kraken's model allows more, with a state -/

/-- **On every Intel machine the converse fails for `bsrl %ecx, %eax`**, at every address. -/
theorem bsr_not_attained [Labels] {c : UserConfig} (intel : ∀ i, (c.cfg.cpu i).vendor = .intel) (p : Std.Rco Int64) :
    ¬ Attains (fun s => s.config = c) (fun _ => True) p (.bsr (.low .rax .W32) (.reg (.low .rcx .W32)))
      (.bitOps (.scan .high .b32 .rax (.reg (.low .rcx)))) := fun attain =>
  have same := bsr_state c p
  have ⟨m, left, no⟩ := bsr_looser_intel (s := bsrEnv c p.upper.toBitVec) (intel 0) same rfl
    (g := .low .rax .W32) (g' := .low .rcx .W32) rfl
  no (attain _ _ _ _ _ _ rfl trivial same rfl (fun _ => trivial) m left)

/-- **On every machine whose processors Rattle's model lists by name the converse fails for `testl %ecx, %ecx`.** -/
theorem test_not_attained [Labels] {c : UserConfig} {family : Chip} (exact' : c.cfg.Exact (.measured family))
    (p : Std.Rco Int64) :
    ¬ Attains (fun s => s.config = c) (fun _ => True) p
      (.test (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rcx .W32))))
      (.arithmetic (.test .b32 (.reg (.low .rcx)) (.reg (.low .rcx)))) := fun attain =>
  have same := bsr_state c p
  have ⟨m, left, no⟩ := test_looser_measured (s := bsrEnv c p.upper.toBitVec) exact' same
    (g := .low .rcx .W32) (g' := .low .rcx .W32)
  no (attain _ _ _ _ _ _ rfl trivial same rfl (fun _ => trivial) m left)

/-- There are such machines, of each kind. -/
theorem machines : (∃ h : Linux.Host, h.Valid .manual ∧ ∀ i, (h.cfg.cpu i).vendor = .intel) ∧
    ∀ family, ∃ h : Linux.Host, h.Valid (.measured family) ∧ h.cfg.Exact (.measured family) :=
  ⟨⟨plainHost 0 .manual, plain_valid (by decide), fun _ => rfl⟩, fun family =>
    ⟨plainHost 0 (.measured family), plain_valid (by decide),
      (plain_config (by decide)).config, fun _ _ h => ⟨0, h⟩⟩⟩

end Agree
