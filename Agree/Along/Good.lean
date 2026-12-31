module

public import Agree.Along.Bytes
public import Agree.Instr.Branch
public import Agree.Instr.Scan
public import Agree.Sweep.Swept
public import Agree.Process.Doppio
public import Agree.Bsrl.Main
public import Doppio.Bytes.Binary.Symbols
public import ConLecheX86.Check.TwoStepStatement
import all Doppio.Start.Text

/-!
# What holds along every run of Doppio's binary

`Safety` says of each step only that it is one of the decoded instruction at an address where the decoder reads one.
The models of Kraken and Rattle agree under three conditions more (`Good`): an instruction of the binary begins at the
program counter, a 32-bit `bsr` does not find zero, and a `ret` finds a low address. `binary_along` proves that they
hold at every state of every run, from what Doppio proves of the checker's text in any layout
(`Strong.TwoStepStatementOf`). The one thing asked besides is about the form of the text (`Forms`).
-/

@[expose] public section
namespace Agree.Along
open Kraken.X64
open Doppio Doppio.Bytes Doppio.Bytes.Binary
open Agree.Decode (Boundary)
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start

/-! ## The labels that an address names -/

/-- The labels in the text of the form `label(%rip)`: 13 in the start code and 29 in the checker. -/
def tableNames : List String := [
  "_start__why_too_large", "_start__verdict", "_start__why_no_map", "_start__why_bad_number",
  "_start__why_unknown", "_start__why_no_file", "_start__why_no_open", "_start__why_no_read",
  "_start__why_parse_accept", "_start__why_no_give_back", "_start__why_bad_code", "_start__doppio", "_start__usage",
  "bi_init__nsteps", "bi_init__steps", "bi_init__strlen", "bi_init__strs", "fr_main__prelude_len",
  "fr_main__prelude_text", "nat_op_tbl", "pf_nat__nil", "pg_line__binfo", "pg_line__desc", "pg_line__hreg",
  "pg_line__hstr", "pg_line__keys", "pi_desc__tab_ctor", "pi_desc__tab_ind", "pi_desc__tab_rec",
  "pi_desc__tab_rule", "pi_desc__tab_type", "pn_blob__lits", "pn_data__bytes", "pn_data__len", "pn_dump__lits",
  "pn_idname__cls", "pn_op__field", "pn_op__hlen", "pn_op__hoff", "pn_op__lits", "pr_hoist__deps", "ps_str__cls"]

def isTable (l : Kraken.Label) : Bool := tableNames.contains l

/-- **The form of a text**: a jump or a call names a label, an address is a register with a number or the address of
one of the tables, and any other constant is a number. -/
def Forms (code : Program) : Prop := ∀ d ∈ code, okDir isTable d = true

set_option maxRecDepth 100000 in
theorem start_forms : Forms Start.code := List.all_eq_true.mp (by decide +kernel)

/-! ## The layer of the binary -/

section
variable {code ro : Program}

theorem layer_start (Λ : Layer binary code ro) : Λ.start = startTextSegment :=
  (List.cons.inj (Λ.code_eq.symm.trans binary_code)).1

theorem layer_text (Λ : Layer binary code ro) : Λ.text = textSegment :=
  (List.cons.inj (List.cons.inj (Λ.code_eq.symm.trans binary_code)).2).1

theorem layer_loaded (Λ : Layer binary code ro) : Λ.startRo = startRodataSegment ∧ Λ.textRo = rodataSegment := by
  have e : binary.loaded = [startTextSegment, startRodataSegment, textSegment, rodataSegment] := by decide +kernel
  have h := Λ.loaded_eq.symm.trans e
  simp only [List.cons.injEq] at h
  exact ⟨h.2.1, h.2.2.2.1⟩

theorem layer_os (Λ : Layer binary code ro) : Λ.os = 841 := by
  have h := walk_data (L := Λ.labels) (ds := osPart) (by decide) Λ.os_holds
  rw [layer_start Λ] at h
  have h : 890 = Λ.os + 49 := h
  omega

/-- The addresses of the tables that the text names. -/
theorem table_addresses : (tableNames.all fun l => match labels.label? l with
    | some a =>
      (Nat.ble 0x402000 a.toBitVec.toNat && Nat.ble a.toBitVec.toNat (0x402000 + startRodataSegment.filesz)) ||
      (Nat.ble 0x30000000 a.toBitVec.toNat && Nat.ble a.toBitVec.toNat (0x30000000 + rodataSegment.filesz))
    | none => true) = true := by decide +kernel

/-- The binary has what `Regular` asks. -/
theorem regular (Λ : Layer binary code ro) (names : Λ.labels = labels) (forms : Forms code) :
    Regular Λ isTable where
  startForms := start_forms
  textForms := forms
  data l a hl ha := by
    rw [names] at ha
    have h := List.all_eq_true.mp table_addresses l (List.contains_iff_mem.mp hl)
    rw [ha] at h
    obtain ⟨r1, r2⟩ := layer_loaded Λ
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    unfold DataAt
    rw [r1, r2]
    rcases h with h | h
    · exact .inl ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
    · exact .inr (.inr ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩)
  calls s hs o n z w t b lt dec := by
    rw [layer_start Λ, layer_text Λ] at hs
    obtain ⟨d, n', ok, -⟩ := swept (sections ▸ hs) b lt
    cases dec.symm.trans ok.reads
    exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp ok.leads).1
  startEnd d e := by
    rw [layer_start Λ, layer_os Λ] at e
    have h : ((decode ((startTextSegment.section binary).bytes (841 - 1) 15)).map (·.2) == some 1) = false := by
      decide +kernel
    rw [e] at h
    cases h
  textEnd d e := by
    rw [layer_text Λ] at e
    have h : ((decode ((textSegment.section binary).bytes (textSegment.filesz - 1) 15)).map (·.2) == some 1) =
      false := by decide +kernel
    rw [e] at h
    cases h

end

/-! ## The three conditions -/

/-- **What an instruction of the binary needs of the state besides `Safety`.** -/
structure Good (p : Proc) : Prop where
  /-- An instruction of the binary begins at the program counter. -/
  starts : Starts p.m.pc
  /-- A `ret` finds an address directly after a call. -/
  returns : ∀ {z w : Width} {next : Int64}, binary.fetch p.m.pc = some (.instr (.regular z w .ret), next) →
    ∀ v : Int, Mem.loadInt p.m.data.dmem p.m.data.regs.rsp.toBitVec 8 = some v →
      CallEnds binary (Int64.ofBitVec (BitVec.ofInt 64 v))
  /-- Such an address is low. -/
  low : ∀ {z w : Width} {next : Int64}, binary.fetch p.m.pc = some (.instr (.regular z w .ret), next) →
    ReturnsLow p.m.data
  /-- A `bsr` with 32 bits reads a register that is not zero. -/
  scans : ∀ {z w : Width} {g : Reg w} {o : RegOrMem w} {next : Int64},
    binary.fetch p.m.pc = some (.instr (.regular z w (.bsr g o)), next) → Scans p.m.data o

/-- One step of `Safety`, at a state where the three conditions hold. -/
def stepGood (args : List (List UInt8)) (p0 p : Proc) (post : Proc → Prop) : Prop :=
  stepSafe binary args p0 p post ∧ Good p

/-- An address after a call is below 2^47. -/
theorem CallEnds.small {a : Int64} (h : CallEnds binary a) : a.toBitVec.toNat < 2 ^ 47 := by
  obtain ⟨s, hs, o, n, z, w, t, -, le, -, rfl⟩ := h
  have := section_low hs
  rw [section_at hs le]
  omega

/-- Control may arrive at an address after a call. -/
theorem CallEnds.arrive {a : Int64} (h : CallEnds binary a) : Bsrl.Arrive a := by
  obtain ⟨s, hs, o, n, z, w, t, b, le, dec, rfl⟩ := h
  have := (decode_pos dec).1
  obtain ⟨d, n', ok, -⟩ := swept hs b (by omega)
  cases dec.symm.trans ok.reads
  show Bsrl.arriveN _ = true
  rw [section_at hs le]
  exact Bsrl.arrive_after (Bool.and_eq_true_iff.mp ok.leads).2

/-- At a `ret` that has a step there is an address on the stack, and the step goes there. -/
theorem step_ret {p : Proc} {z w : Width} {next : Int64}
    (e : binary.fetch p.m.pc = some (.instr (.regular z w .ret), next)) (h : Doppio.step binary p fun _ => True) :
    ∃ v : Int, Mem.loadInt p.m.data.dmem p.m.data.regs.rsp.toBitVec 8 = some v ∧
      ∀ {C : Int64 → Prop}, C (Int64.ofBitVec (BitVec.ofInt 64 v)) → Doppio.step binary p fun q => C q.m.pc := by
  unfold Doppio.step at h ⊢
  rw [e] at h ⊢
  have h : (Kraken.require_access require_read_access (p.m.data.regs.get64 .rsp) 8 _).All _ := h
  rw [Kraken.Effects.All_require_read_access] at h
  cases v : Mem.loadInt p.m.data.dmem (p.m.data.regs.get64 .rsp) Width.W64.bytes with
  | none => rw [v] at h; exact h.elim
  | some i =>
    refine ⟨i, v, fun {C} c => ?_⟩
    show (Kraken.require_access require_read_access (p.m.data.regs.get64 .rsp) 8 _).All _
    rw [Kraken.Effects.All_require_read_access, v]
    exact c

/-- Every `bsr` of the binary with 32 bits is one of the four that `Bsrl` treats. -/
theorem bsr_site {pc : Int64} {z : Width} {g : Reg .W32} {o : RegOrMem .W32} {next : Int64}
    (start : Starts pc) (e : binary.fetch pc = some (.instr (.regular z .W32 (.bsr g o)), next)) :
    ∃ w ∈ Bsrl.windows, pc = Bsrl.addr w.bsr := by
  obtain ⟨s, hs, x, n, rfl, rfl, le, ok⟩ := start.swept e
  obtain ⟨w, hw, same⟩ := List.any_eq_true.mp ok.leads
  have same : s.addr + (x + n) - n = w.bsr := Nat.eq_of_beq_eq_true same
  refine ⟨w, hw, Bsrl.eq_addr ?_⟩
  rw [section_at hs (by omega)]
  omega

/-- **The three conditions hold along every run in which they hold of the addresses**, from the entry on. -/
theorem good_of_along {args : List (List UInt8)} {p0 : Proc} {Q : Proc → Prop} {p : Proc} (inv : Bsrl.Inv p)
    (h : Eventually (stepAlong binary args p0) Q p) : Eventually (stepGood args p0) Q p := by
  induction h with
  | done p h => exact .done p h
  | step p mid now _ ih =>
    obtain ⟨now, starts, returns⟩ := now
    have plain := step_of_stepSafe now
    have some := step_mono (fun _ _ => trivial) plain
    have starts : Starts p.m.pc := starts_iff.2 starts
    have next : Doppio.step binary p Bsrl.Inv := by
      obtain ⟨d, a, e⟩ := step_fetches some
      obtain ⟨s, hs, o, n, here, rfl, le, ok⟩ := starts.swept e
      have after := section_at hs le
      refine Bsrl.inv_step (n := n) inv e ?_ (after ▸ ok.leads) some fun ⟨z, w, a, e⟩ => ?_
      · rw [after, here, section_at hs (by omega)]
        omega
      · obtain ⟨v, hv, go⟩ := step_ret e some
        exact go (C := Bsrl.Arrive) (returns e v hv).arrive
    refine .step p (fun q => mid q ∧ Bsrl.Inv q) ⟨stepSafe_and now next, starts, returns, ?_, ?_⟩
      fun q hq => ih q hq.1 hq.2
    · intro z w a e u hu
      obtain ⟨v, hv, -⟩ := step_ret e some
      rw [hu.unique (value_of_load (w := .W64) hv)]
      exact (returns e v hv).small
    · intro z w g o a e
      cases w <;> first | trivial | skip
      obtain ⟨w, hw, here⟩ := bsr_site starts e
      obtain ⟨a', e'⟩ := Bsrl.guard_bsr hw
      rw [here, e'] at e
      cases e
      exact Bsrl.inv_site inv hw here

section
variable {code ro : Program}

/-- **Along every run of the binary the three conditions hold**: `Safety` with them in it. -/
theorem binary_along (Λ : Layer binary code ro) (names : Λ.labels = labels) (forms : Forms code)
    (h64 : System.Platform.numBits = 64) (h : Strong.TwoStepStatementOf code ro)
    {args : List (List UInt8)} {p0 : Proc} (hp : Entry binary args p0) :
    Eventually (stepGood args p0) (fun q => StartsAt binary q.m.pc ∧ ∃ status, Exits binary q status) p0 := by
  obtain ⟨closed, parse, fold, calls, -⟩ := h
  have chain := Λ.chain closed.base parse fold
  refine good_of_along (.inl ?_)
    (@Laid.along binary code ro Λ _ chain.wfl (laid_of_chain Λ chain) _ (regular Λ names forms) _ h64 calls args p0 hp)
  rw [hp.pc]
  show Bsrl.arriveN _ = true
  decide +kernel

end
end Agree.Along
