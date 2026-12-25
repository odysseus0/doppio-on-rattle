module

public import Doppio.Bytes.Binary.Data
public import Doppio.Start.CommandLine
public import X86User.Linux.Execve.Stack
public import Agree.Memory

/-!
# Doppio's binary and its command line, as Rattle's `execve` sees them

`doppio_parsed`: Rattle's loader reads in the headers of Doppio's binary the four segments that Doppio reads there.
The rest is about bytes: Rattle's `argBlock` and `cStrings` put the command line on the stack in the form of Doppio's
`ArgsAt`.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux
open Doppio (binary)
open Doppio.Bytes.Binary (startTextSegment startRodataSegment textSegment rodataSegment)

/-! ## The file -/

/-- **Doppio's binary** as a file of Rattle's model. -/
def doppioFile : X86.User.File := ⟨binary.size, fun i => BitVec.ofNat 8 (binary.byte i)⟩

/-- A segment as Rattle's loader has it. None of the segments of the binary may be written to. -/
def loadedAs (g : Doppio.Segment) : Elf.Segment :=
  ⟨g.addr, g.memsz, g.offset, g.filesz, true, false, g.flags % 2 == 1⟩

theorem binary_loaded :
    binary.loaded = [startTextSegment, startRodataSegment, textSegment, rodataSegment] := by decide +kernel

theorem binary_entry : binary.entry = 0x401000 := by decide +kernel

/-- What Rattle's loader reads in the headers of the binary. -/
def doppioElf : Elf where
  kind := .exec
  entry := 0x401000
  segments := [startTextSegment, startRodataSegment, textSegment, rodataSegment].map loadedAs
  emptySegments := []
  alignments := [0x1000, 0x1000, 0x1000, 0x1000]
  phdr := 0
  phnum := 5
  executableStack := false
  interpreter := none

/-- **Rattle's loader accepts Doppio's binary**, and reads in it the segments that Doppio reads. -/
theorem doppio_parsed : Elf.parse doppioFile = some doppioElf := by decide +kernel

theorem doppioFile_get (i : Nat) : doppioFile.get i = BitVec.ofNat 8 (binary.byte i) := by
  unfold File.get
  split
  · rfl
  · rename_i past
    have : ¬ i < binary.size := fun h => past (ltb_iff.2 h)
    unfold Doppio.File.byte
    rw [if_neg this]

/-- The same file as a list of bytes. -/
theorem doppioFile_ofList :
    doppioFile = .ofList ((binary.bytes 0 binary.size).map (BitVec.ofNat 8)) := by
  have general : ∀ f : Doppio.File, (⟨f.size, fun i => BitVec.ofNat 8 (f.byte i)⟩ : X86.User.File) =
      .ofList ((f.bytes 0 f.size).map (BitVec.ofNat 8)) := by
    intro f
    have length : ((f.bytes 0 f.size).map (BitVec.ofNat 8)).length = f.size := by
      simp only [Doppio.File.bytes, List.length_map, List.length_range]
    unfold File.ofList
    rw [length]
    congr 1
    funext i
    rw [List.getD_eq_getElem?_getD]
    by_cases h : i < f.size
    · simp only [Doppio.File.bytes, List.getElem?_map, List.getElem?_range h, Option.map_some,
        Option.getD_some, Nat.zero_add]
    · rw [List.getElem?_eq_none (by omega)]
      unfold Doppio.File.byte
      rw [if_neg h]
      rfl
  exact general binary

/-- No segment is larger in memory than in the file, and none is empty. -/
theorem segment_sizes {g : Doppio.Segment} (member : g ∈ binary.loaded) :
    g.memsz = g.filesz ∧ g.filesz ≠ 0 := by
  rw [binary_loaded] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

theorem loadedAs_mem {g : Doppio.Segment} (member : g ∈ binary.loaded) : loadedAs g ∈ doppioElf.segments :=
  List.mem_map_of_mem (binary_loaded ▸ member)

theorem loadedAs_contains {g : Doppio.Segment} {i : Nat} (small : i < g.memsz) :
    (loadedAs g).contains (g.addr + i) = true := by
  rw [Elf.Segment.contains, Bool.and_eq_true, leb_iff, ltb_iff, Elf.Segment.pageStart, Elf.Segment.pageEnd]
  unfold pageBytes loadedAs
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem loadedAs_byte {g : Doppio.Segment} (member : g ∈ binary.loaded) (i : Nat) :
    (loadedAs g).byte doppioFile (g.addr + i) = BitVec.ofNat 8 (binary.byte (g.offset + i)) := by
  have ⟨same, filled⟩ := segment_sizes member
  have no : ((loadedAs g).fileSize == 0 || ((loadedAs g).fileSize <ᵇ (loadedAs g).memSize &&
      (loadedAs g).addr + (loadedAs g).fileSize ≤ᵇ g.addr + i)) = false := by
    have : ((loadedAs g).fileSize <ᵇ (loadedAs g).memSize) = false :=
      Bool.eq_false_iff.2 fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq (ltb_iff.1 h : g.filesz < g.memsz) same)
    rw [this, Bool.false_and, Bool.or_false]
    exact beq_eq_false_iff_ne.2 filled
  unfold Elf.Segment.byte
  simp only [no, Bool.false_eq_true, if_false]
  rw [doppioFile_get]
  congr 2
  show g.offset + (g.addr + i) - g.addr = _
  omega

/-! ## The bytes of the command line -/

/-- The two models cut a word into the same bytes. -/
theorem toBytes_same (v : BitVec 64) : (Int.toBytes 8 v.toInt).map (·.toBitVec) = Bits.toBytes v := by
  refine List.ext_getElem (by rw [List.length_map, Int.toBytes_length]; rfl) fun i h h' => ?_
  rw [List.length_map] at h
  rw [List.getElem_map, ← byte_ofBytes _ i h 64 (by rw [Int.toBytes_length]),
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  simp [Bits.toBytes]

theorem flatMap_words : ∀ {ws : List U64} {k j : Nat}, j < 8 →
    (ws.flatMap Bits.toBytes)[8 * k + j]? = ws[k]?.bind fun w => (Bits.toBytes w)[j]?
  | [], _, _, _ => by simp
  | w :: ws, 0, j, small => by
    have length : (Bits.toBytes w).length = 8 := rfl
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega)]
    rfl
  | w :: ws, k + 1, j, small => by
    have length : (Bits.toBytes w).length = 8 := rfl
    rw [List.flatMap_cons, List.getElem?_append_right (by omega),
      show 8 * (k + 1) + j - (Bits.toBytes w).length = 8 * k + j by omega, flatMap_words small]
    rfl

/-- Where the string `i` starts, counted from the first. -/
def offsetOf (strings : List (List Byte)) (i : Nat) : Nat := (Stack.cStrings (strings.take i)).length

theorem pointers_get : ∀ {strings : List (List Byte)} {a i : Nat}, i < strings.length →
    (Stack.pointers a strings)[i]? = some (Bits.ofNat 64 (a + offsetOf strings i))
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | s :: strings, a, i + 1, h => by
    rw [Stack.pointers, List.getElem?_cons_succ, pointers_get (Nat.lt_of_succ_lt_succ h)]
    simp only [offsetOf, Stack.cStrings, List.take_succ_cons, List.flatMap_cons, List.length_append,
      List.length_singleton]
    congr 2
    omega

theorem cStrings_append (s t : List (List Byte)) :
    Stack.cStrings (s ++ t) = Stack.cStrings s ++ Stack.cStrings t := List.flatMap_append

/-- The bytes of the string `i` and its zero byte. -/
theorem cStrings_get {strings : List (List Byte)} {i j : Nat} (h : i < strings.length)
    (small : j < strings[i].length + 1) :
    (Stack.cStrings strings)[offsetOf strings i + j]? = (strings[i] ++ [0#8])[j]? := by
  have split : Stack.cStrings strings = Stack.cStrings (strings.take i) ++
      ((strings[i] ++ [0#8]) ++ Stack.cStrings (strings.drop (i + 1))) := by
    conv => lhs; rw [← List.take_append_drop i strings, cStrings_append, List.drop_eq_getElem_cons h]
    rfl
  rw [split, offsetOf, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using small)]

theorem pointers_length (strings : List (List Byte)) (a : Nat) :
    (Stack.pointers a strings).length = strings.length + 1 := by
  induction strings generalizing a with
  | nil => rfl
  | cons s strings ih => rw [Stack.pointers, List.length_cons, ih, List.length_cons]

section
variable {a : Nat} {args env : List (List Byte)} {auxv : Auxv}

theorem argBlock_long : 8 * (args.length + 2) ≤ (Stack.argBlock a args env auxv).length := by
  have flat : ∀ ws : List U64, (ws.flatMap Bits.toBytes).length = 8 * ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have length : (Bits.toBytes w).length = 8 := rfl
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      omega
  unfold Stack.argBlock
  rw [flat, List.length_cons, List.length_append, List.length_append, pointers_length]
  omega

theorem argBlock_count {j : Nat} (small : j < 8) :
    (Stack.argBlock a args env auxv)[j]? = (Bits.toBytes (Bits.ofNat 64 args.length))[j]? := by
  have := flatMap_words (ws := Bits.ofNat 64 args.length :: (Stack.pointers a args ++
    Stack.pointers (a + (Stack.cStrings args).length) env ++ Stack.auxWords auxv)) (k := 0) small
  rw [Nat.mul_zero, Nat.zero_add] at this
  exact this

theorem argBlock_pointer {i j : Nat} (h : i < args.length) (small : j < 8) :
    (Stack.argBlock a args env auxv)[8 + 8 * i + j]? =
      (Bits.toBytes (Bits.ofNat 64 (a + offsetOf args i)))[j]? := by
  unfold Stack.argBlock
  rw [show 8 + 8 * i + j = 8 * (i + 1) + j by omega, flatMap_words small, List.getElem?_cons_succ,
    List.append_assoc, List.getElem?_append_left (by rw [pointers_length]; omega), pointers_get h]
  rfl
end

end Agree
