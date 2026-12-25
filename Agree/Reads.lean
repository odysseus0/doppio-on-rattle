module

public import Agree.AcceptBinary
public import Agree.DecodeBinary
public import Agree.ProcessDoppio

/-!
# `Reads` for Doppio's binary

The condition `Reads` of `doppio_carried` holds for the file `Doppio.binary`, on every processor that
has CMOV. The code is the two sections of the file, and a run may fetch where Doppio's decoder, started
at the front of a section, begins an instruction.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Insn
open Kraken.X64 (Width MachineData Operation)
open Doppio (binary)
open Doppio.Bytes (Decoded Section)
open Doppio.Bytes.Binary (startText text startTextSegment textSegment)
open Decode (Boundary AgreeAt Accepted translate)
open ConLecheX86.Start (OsCall Proc)

variable {calls : OsCall → MachineData → Prop}

/-! ## The side conditions and the code -/

/-- The address of an instruction of the section. -/
def StartsIn (s : Section) (pc : Int64) : Prop := ∃ o, Boundary s o ∧ o < s.size ∧ pc = s.at o

/-- **An instruction of Doppio's binary starts at `pc`.** -/
def Starts (pc : Int64) : Prop := StartsIn startText pc ∨ StartsIn text pc

/-- **The side conditions of a run of Doppio's binary.** `calls` is what the system calls need; `Reads` does
not depend on it. -/
def side (calls : OsCall → MachineData → Prop := fun _ _ => True) : Side :=
  ⟨Starts, Fits, Fits.again, calls⟩

/-- The address of a section, and its bytes. -/
def contents (s : Section) : Nat × List Byte := (s.addr, (s.bytes 0 s.size).map (BitVec.ofNat 8))

/-- **The code of Doppio's binary**: 890 bytes at `0x401000` and 252718 bytes at `0x20000000`. -/
def code : List (Nat × List Byte) := [contents startText, contents text]

/-! ## One instruction -/

/-- Both decoders read the same, and it is accepted: then the models agree on it. -/
theorem means {pc next : Int64} {d : Decoded} {i : Instr} (same : translate d = some i)
    (ok : accepts next d = true) : Means (side calls) ⟨pc, next⟩ d i := by
  cases d with
  | syscall => cases same; rfl
  | jcc cc distance => cases same; exact ⟨rfl, low_of_reaches ok⟩
  | instr i' =>
    cases i' with
    | avx => cases ok
    | regular size w op =>
      cases size with
      | W64 => exact covers_operation (p := ⟨pc, next⟩) same ok
      | _ => cases ok

/-! ## Fetching -/

theorem binary_code : binary.code = [startTextSegment, textSegment] := by decide +kernel

/-- The sections do not overlap, and lie in the lower half of the address space. -/
theorem at_toNat {s : Section} (which : s = startText ∨ s = text) {o : Nat} (le : o ≤ s.size) :
    (s.at o).toBitVec.toNat = s.addr + o ∧ s.addr + o < 2 ^ 47 := by
  have small : s.addr + o < 2 ^ 47 := by
    rcases which with rfl | rfl
    · have : o ≤ 890 := le
      show 0x401000 + o < _
      omega
    · have : o ≤ 252718 := le
      show 0x20000000 + o < _
      omega
  refine ⟨?_, small⟩
  show (s.addr + o) % 2 ^ 64 = _
  omega

theorem at_add (s : Section) (o n : Nat) : s.at o + Int64.ofNat n = s.at (o + n) := by
  unfold Section.at
  rw [← Int64.ofNat_add, Nat.add_assoc]

/-- What the processor fetches from the file is what the decoder reads from the section. -/
theorem fetch_at {s : Section} (which : s = startText ∨ s = text) {o : Nat} (lt : o < s.size)
    {d : Decoded} {next : Int64} (e : binary.fetch (s.at o) = some (d, next)) :
    ∃ n, Doppio.Bytes.decode (s.bytes o 15) = some (d, n) ∧ next = s.at (o + n) ∧
      o + n ≤ s.size := by
  have ⟨address, _⟩ := at_toNat which (Nat.le_of_lt lt)
  have found : ∃ g : Doppio.Segment, g.section binary = s ∧
      binary.code.find? (fun g => g.addr ≤ (s.at o).toBitVec.toNat &&
        (s.at o).toBitVec.toNat < g.addr + g.filesz) = some g := by
    rw [address, binary_code]
    rcases which with rfl | rfl
    · refine ⟨startTextSegment, rfl, ?_⟩
      have : o < 890 := lt
      have yes : (decide (startTextSegment.addr ≤ startText.addr + o) &&
          decide (startText.addr + o < startTextSegment.addr + startTextSegment.filesz)) = true := by
        show (decide (0x401000 ≤ 0x401000 + o) && decide (0x401000 + o < 0x401000 + 890)) = true
        rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      rw [List.find?_cons, yes]
    · refine ⟨textSegment, rfl, ?_⟩
      have : o < 252718 := lt
      have no : (decide (startTextSegment.addr ≤ text.addr + o) &&
          decide (text.addr + o < startTextSegment.addr + startTextSegment.filesz)) = false := by
        show (decide (0x401000 ≤ 0x20000000 + o) && decide (0x20000000 + o < 0x401000 + 890)) = false
        rw [decide_eq_false (show ¬ 0x20000000 + o < 0x401000 + 890 by omega), Bool.and_false]
      have yes : (decide (textSegment.addr ≤ text.addr + o) &&
          decide (text.addr + o < textSegment.addr + textSegment.filesz)) = true := by
        show (decide (0x20000000 ≤ 0x20000000 + o) && decide (0x20000000 + o < 0x20000000 + 252718)) = true
        rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      rw [List.find?_cons, no, List.find?_cons, yes]
  obtain ⟨g, rfl, found⟩ := found
  unfold Doppio.File.fetch at e
  dsimp only at e
  rw [found] at e
  dsimp only at e
  rw [address, show g.offset + ((g.section binary).addr + o - g.addr) = g.offset + o by
    show g.offset + (g.addr + o - g.addr) = _
    omega] at e
  split at e
  · cases e
  rename_i d' n dec
  split at e
  · rename_i fits
    cases e
    refine ⟨n, dec, at_add _ _ _, ?_⟩
    have : g.addr + o + n ≤ g.addr + g.filesz := fits
    show o + n ≤ g.filesz
    omega
  · cases e

/-! ## The theorem -/

theorem reads_section {s : Section} (which : s = startText ∨ s = text)
    (agrees : ∀ {o}, Boundary s o → o < s.size → AgreeAt s o) (accepted : Accepted s 0 s.size)
    {config : UserConfig} (cmov : config.Supports [.cmov]) {pc next : Int64} {d : Decoded}
    (start : StartsIn s pc) (e : binary.fetch pc = some (d, next)) :
    ∃ bytes i, (∃ before after, (contents s).2 = before ++ (bytes ++ after) ∧
        pc.toBitVec.toNat = (contents s).1 + before.length) ∧
      pc.toBitVec.toNat + bytes.length ≤ 2 ^ 47 ∧
      pc.toBitVec + BitVec.ofNat 64 bytes.length = next.toBitVec ∧
      (∀ j, Decodes (config.cfg.cpu j) bytes i) ∧ Means (side calls) ⟨pc, next⟩ d i := by
  obtain ⟨o, boundary, lt, rfl⟩ := start
  obtain ⟨n, dec, rfl, le⟩ := fetch_at which lt e
  obtain ⟨d', n', i, dec', same, decodes⟩ := (agrees boundary lt).decodes
  obtain ⟨d'', n'', dec'', ok⟩ := accepted.all boundary lt
  rw [dec] at dec' dec''
  cases dec'
  cases dec''
  have length (o n : Nat) : ((s.bytes o n).map (BitVec.ofNat 8)).length = n := by
    rw [List.length_map, Decode.bytes_length]
  refine ⟨_, i, ⟨(s.bytes 0 o).map (BitVec.ofNat 8), (s.bytes (o + n) (s.size - (o + n))).map
    (BitVec.ofNat 8), ?_, ?_⟩, ?_, ?_, fun j => decodes _ ?_, means same ok⟩
  · show (s.bytes 0 s.size).map _ = _
    rw [← List.map_append, ← List.map_append, ← Decode.bytes_append]
    have := Decode.bytes_append s 0 o (n + (s.size - (o + n)))
    rw [Nat.zero_add, show o + (n + (s.size - (o + n))) = s.size by omega] at this
    rw [this]
  · rw [length]
    exact (at_toNat which (Nat.le_of_lt lt)).1
  · rw [length, (at_toNat which (Nat.le_of_lt lt)).1]
    have := (at_toNat which le).2
    omega
  · rw [length]
    exact congrArg Int64.toBitVec (at_add s o n)
  · have := cmov j
    simpa using this

/-- **The decoders and the models agree on Doppio's binary**: the condition `Reads` of
`doppio_carried`, on processors that have CMOV, for all of Rattle's modelled instruction set. -/
theorem reads {config : UserConfig} (cmov : config.Supports [.cmov]) :
    Reads binary (side calls) code (fun _ _ _ => true) config := by
  intro pc d next start e
  rcases start with start | start
  · obtain ⟨bytes, i, inside, rest⟩ := reads_section (.inl rfl) Decode.startText_agrees
      Decode.startText_accepted cmov start e
    exact ⟨bytes, i, ⟨_, .head _, inside⟩, rest.1, rest.2.1, rest.2.2.1, fun _ _ => rfl, rest.2.2.2⟩
  · obtain ⟨bytes, i, inside, rest⟩ := reads_section (.inr rfl) Decode.text_agrees
      Decode.text_accepted cmov start e
    exact ⟨bytes, i, ⟨_, .tail _ (.head _), inside⟩, rest.1, rest.2.1, rest.2.2.1, fun _ _ => rfl,
      rest.2.2.2⟩

/-- Rattle's own condition on the processors of a Linux machine includes CMOV. -/
theorem cmov_of_valid {config : UserConfig} {e : Evidence} (valid : config.Valid e) :
    config.Supports [.cmov] := by
  intro j
  have := List.all_eq_true.1 (valid.features j) .cmov (by decide)
  simpa using this

/-! ## What is left to show along a run -/

theorem Starts.low {pc : Int64} (h : Starts pc) : Low pc.toBitVec := by
  rcases h with ⟨o, _, lt, rfl⟩ | ⟨o, _, lt, rfl⟩
  · have ⟨e, small⟩ := at_toNat (.inl rfl) (Nat.le_of_lt lt)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) small
  · have ⟨e, small⟩ := at_toNat (.inr rfl) (Nat.le_of_lt lt)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) small

theorem starts_entry : Starts (Int64.ofNat binary.entry) :=
  .inl ⟨0, .front, by decide, by decide +kernel⟩

/-- The address after an instruction is the start of the next one, or the end of the section. -/
theorem Starts.next {pc next : Int64} {d : Decoded} (h : Starts pc)
    (e : binary.fetch pc = some (d, next)) :
    Starts next ∨ next = startText.at startText.size ∨ next = text.at text.size := by
  rcases h with ⟨o, boundary, lt, rfl⟩ | ⟨o, boundary, lt, rfl⟩
  · obtain ⟨n, dec, rfl, le⟩ := fetch_at (.inl rfl) lt e
    rcases Nat.lt_or_eq_of_le le with inside | last
    · exact .inl (.inl ⟨_, .next boundary lt dec, inside, rfl⟩)
    · exact .inr (.inl (by rw [last]))
  · obtain ⟨n, dec, rfl, le⟩ := fetch_at (.inr rfl) lt e
    rcases Nat.lt_or_eq_of_le le with inside | last
    · exact .inl (.inr ⟨_, .next boundary lt dec, inside, rfl⟩)
    · exact .inr (.inr (by rw [last]))

/-- The kernel's check, at an instruction that is fetched. -/
theorem Starts.accepts {pc next : Int64} {d : Decoded} (h : Starts pc)
    (e : binary.fetch pc = some (d, next)) : accepts next d = true := by
  have one {s : Section} (which : s = startText ∨ s = text) (accepted : Accepted s 0 s.size)
      (start : StartsIn s pc) : Agree.accepts next d = true := by
    obtain ⟨o, boundary, lt, rfl⟩ := start
    obtain ⟨n, dec, rfl, -⟩ := fetch_at which lt e
    obtain ⟨d', n', dec', ok⟩ := accepted.all boundary lt
    rw [dec] at dec'
    cases dec'
    exact ok
  rcases h with h | h
  · exact one (.inl rfl) Decode.startText_accepted h
  · exact one (.inr rfl) Decode.text_accepted h

/-- **What a proof about the runs has to give at each state**: an instruction starts there, a 32-bit `bsr`
has a source that is not zero, and a system call has what `calls` asks. -/
structure OnTrack (calls : OsCall → MachineData → Prop) (p : Proc) : Prop where
  start : Starts p.m.pc
  scans : ∀ g g' next,
    binary.fetch p.m.pc = some (.instr (.regular .W64 .W32 (.bsr g (.reg g'))), next) →
    p.m.data.regs.get g' ≠ 0
  call : ∀ next c, binary.fetch p.m.pc = some (.syscall, next) →
    p.m.data.regs.rax.toNat = Doppio.sysNumber c → calls c p.m.data

/-- **`OnTrack` is enough** for the hypothesis `safe` of `doppio_carried`. The condition on `ret` comes for
free, since the run goes on at the start of an instruction. -/
theorem eventually_side {args : List (List UInt8)} {p0 p : Proc} {P : Proc → Prop}
    (h : Eventually (fun p post => Doppio.stepSafe binary args p0 p post ∧ OnTrack calls p)
      (fun q => Starts q.m.pc ∧ P q) p) :
    Eventually (doppio binary args p0 (side calls)).step
      (fun q => (side calls).starts q.m.pc ∧ P q) p := by
  induction h with
  | done p here => exact .done p here
  | step p mid now later ih =>
    have ⟨step, track⟩ := now
    have starts : ∀ y, mid y → Starts y.m.pc := fun y m => by
      cases later y m with
      | done _ here => exact here.1
      | step _ _ now _ => exact now.2.start
    refine .step p mid ⟨step, track.start, fun {w op next} e => ?_, track.call _ _⟩ ih
    have ok := track.start.accepts e
    show Fits ⟨p.m.pc, next⟩ op p.m.data
    cases op
    case bsr g o =>
      cases w <;> cases o <;> first | trivial | exact track.scans _ _ _ e | cases ok
    case ret =>
      letI := Doppio.noLabels
      unfold Doppio.stepSafe at step
      simp only [e] at step
      have run := allows_of_allP (post := fun m => mid ⟨m, p.input⟩) step
      exact returnsLow_of_outcomes (p := ⟨p.m.pc, next⟩) run fun m here => (starts _ here).low
    all_goals trivial

end Agree
