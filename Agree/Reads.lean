module

public import Agree.Instr.All
public import Agree.Process.Doppio
public import Agree.Sweep.Swept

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
open Doppio.Bytes.Binary (startText text)
open Decode (translate)
open ConLecheX86.Start (OsCall Proc)

variable {calls : OsCall → MachineData → Prop}

/-! ## The side conditions and the code -/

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

/-! ## The theorem -/

/-- **The decoders and the models agree on Doppio's binary**: the condition `Reads` of
`doppio_carried`, on processors that have CMOV, for all of Rattle's modelled instruction set. -/
theorem reads {config : UserConfig} (cmov : config.Supports [.cmov]) :
    Reads binary (side calls) code (fun _ _ _ => true) config := by
  intro pc d next start e
  obtain ⟨s, member, o, n, rfl, rfl, le, ok⟩ := Starts.swept start e
  obtain ⟨i, same, decodes⟩ := ok.decodes
  have length (o n : Nat) : ((s.bytes o n).map (BitVec.ofNat 8)).length = n := by
    rw [List.length_map, Decode.bytes_length]
  have low := section_low member
  have here := section_at member (show o ≤ s.size by omega)
  refine ⟨(s.bytes o n).map (BitVec.ofNat 8), i, ⟨contents s, ?_, (s.bytes 0 o).map (BitVec.ofNat 8),
    (s.bytes (o + n) (s.size - (o + n))).map (BitVec.ofNat 8), ?_, ?_⟩, ?_, ?_, fun j => decodes _ ?_,
    fun _ _ => rfl, means same ok.accepted⟩
  · rw [sections] at member
    exact List.mem_map_of_mem (f := contents) member
  · show (s.bytes 0 s.size).map _ = _
    rw [← List.map_append, ← List.map_append, ← Decode.bytes_append]
    have := Decode.bytes_append s 0 o (n + (s.size - (o + n)))
    rw [Nat.zero_add, show o + (n + (s.size - (o + n))) = s.size by omega] at this
    rw [this]
  · rw [length]
    exact here
  · rw [length, here]
    omega
  · rw [length]
    refine congrArg Int64.toBitVec (show s.at o + Int64.ofNat n = s.at (o + n) from ?_)
    unfold Section.at
    rw [← Int64.ofNat_add, Nat.add_assoc]
  · simpa using cmov j

/-- Rattle's own condition on the processors of a Linux machine includes CMOV. -/
theorem cmov_of_valid {config : UserConfig} {e : Evidence} (valid : config.Valid e) :
    config.Supports [.cmov] := by
  intro j
  have := List.all_eq_true.1 (valid.features j) .cmov (by decide)
  simpa using this

end Agree
