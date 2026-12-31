module

public import Agree.Sweep.Binary
public import Doppio.Headline.Bridge

/-!
# Every instruction of Doppio's binary

`Starts pc` says that an instruction of the binary begins at `pc`. `Starts.swept` is what the sweep shows of it: the
decoders agree on it, the instruction files treat its form, and it does not lead into a guard of a `bsrl`.
-/

@[expose] public section
namespace Agree
open Doppio (binary)
open Doppio (at_toNat)
open Doppio.Bytes (Decoded)
open Doppio.Bytes (Section)
open Doppio.Bytes.Binary (startText text startTextSegment textSegment)
open Decode (Boundary Passed)

theorem binary_code : binary.code = [startTextSegment, textSegment] := by decide +kernel

theorem sections : binary.sections = [startText, text] := congrArg (List.map _) binary_code

/-- The sections lie in the lower half of the address space. -/
theorem section_low {s : Section} (h : s ∈ binary.sections) : s.addr + s.size < 2 ^ 47 := by
  rw [sections] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

theorem section_at {s : Section} (h : s ∈ binary.sections) {o : Nat} (le : o ≤ s.size) :
    (s.at o).toBitVec.toNat = s.addr + o := by
  have := section_low h
  exact at_toNat (by omega)

/-- The address of an instruction of the section. -/
def StartsIn (s : Section) (pc : Int64) : Prop := ∃ o, Boundary s o ∧ o < s.size ∧ pc = s.at o

/-- **An instruction of Doppio's binary starts at `pc`.** -/
def Starts (pc : Int64) : Prop := StartsIn startText pc ∨ StartsIn text pc

theorem starts_iff {pc : Int64} : Starts pc ↔ ∃ s ∈ binary.sections, StartsIn s pc := by
  rw [sections]
  simp [Starts]

/-- **What the sweep shows**, by the offset in a section. -/
theorem swept {s : Section} (h : s ∈ binary.sections) {o : Nat} (b : Boundary s o) (lt : o < s.size) :
    ∃ d n, Passed s o d n ∧ o + n ≤ s.size := by
  rw [sections] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact Decode.startText_walk.all b lt
  · exact Decode.text_walk.all b lt

/-- **What the sweep shows of the instruction that the processor fetches at `pc`.** -/
theorem Starts.swept {pc next : Int64} {d : Decoded} (h : Starts pc) (e : binary.fetch pc = some (d, next)) :
    ∃ s ∈ binary.sections, ∃ o n, pc = s.at o ∧ next = s.at (o + n) ∧ o + n ≤ s.size ∧ Passed s o d n := by
  obtain ⟨s, member, o, b, lt, rfl⟩ := starts_iff.1 h
  obtain ⟨d', n, ok, le⟩ := Agree.swept member b lt
  have found := Doppio.fetch_of_machine (f := binary) (by rw [binary_code]; decide) (by rw [binary_code]; decide)
    ⟨s, member, o, n, le, rfl, rfl, ok.reads⟩
  cases e.symm.trans found
  exact ⟨s, member, o, n, rfl, rfl, le, ok⟩

end Agree
