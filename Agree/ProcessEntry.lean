-- The lemmas under "From Rattle's proof of its demo" are Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import Agree.ProcessEntryFile
public import Agree.ProcessKernelStart
public import Agree.ProcessStart
public import Agree.Reads

/-!
# The process that `execve` makes from Doppio's binary

Rattle's `Loaded` describes the process that Linux makes from a file. For Doppio's binary, `start` is the state of
Doppio's model that agrees with it: its memory holds exactly the bytes that the process can read. `start_entry` proves
Doppio's `Entry` of this state, and `start_here` the relation `Here`.

One condition is needed: `8 ≤ launch.stackBytes`, so that the 8 bytes below the first stack pointer are mapped. Linux
maps 32 pages more than the strings of the command line and the environment take. The condition excludes launches where
the pointers to these strings use up the 32 pages, which takes more than 15,000 strings (`room_of_few`), and a stack
limit that the command line and the environment use up to the last few bytes. Then Linux may map the bytes only when the
first `call` touches them.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux
open Doppio (binary Entry)
open Doppio.Bytes.Binary (startTextSegment textSegment)
open ConLecheX86.Start (Proc HasAt CStr ArgsAt)

variable {x : ProcessImage} {boot : Boot} {launch : Launch}

/-! ## The start state -/

/-- A finite map of any bytes below `n`. -/
theorem exists_memory (byte : Nat → Option Byte) (n : Nat) : ∃ d : DataMem, ∀ la : BitVec 64,
    d[la]? = if la.toNat < n then (byte la.toNat).map UInt8.ofBitVec else none := by
  induction n with
  | zero => exact ⟨∅, fun la => by simp⟩
  | succ n ih =>
    obtain ⟨d, h⟩ := ih
    cases e : byte n with
    | none =>
      refine ⟨d, fun la => (h la).trans ?_⟩
      by_cases at_ : la.toNat = n
      · rw [if_neg (by omega), if_pos (by omega), at_, e]
        rfl
      · by_cases low : la.toNat < n
        · rw [if_pos low, if_pos (by omega)]
        · rw [if_neg low, if_neg (by omega)]
    | some b =>
      by_cases small : n < 2 ^ 64
      · refine ⟨d.insert (BitVec.ofNat 64 n) (.ofBitVec b), fun la => ?_⟩
        rw [Std.ExtHashMap.getElem?_insert, h]
        by_cases at_ : la.toNat = n
        · have : BitVec.ofNat 64 n = la := BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, at_])
          rw [if_pos (beq_iff_eq.2 this), if_pos (by omega), at_, e]
          rfl
        · have : (BitVec.ofNat 64 n == la) = false := beq_eq_false_iff_ne.2 fun same => at_ (by
            rw [← same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small])
          rw [this, if_neg Bool.false_ne_true]
          by_cases low : la.toNat < n
          · rw [if_pos low, if_pos (by omega)]
          · rw [if_neg low, if_neg (by omega)]
      · refine ⟨d, fun la => (h la).trans ?_⟩
        have := la.isLt
        rw [if_pos (by omega), if_pos (by omega)]

/-- The bytes that the process can read. -/
noncomputable def startMemory (x : ProcessImage) : DataMem := Classical.choose (exists_memory x.byteAt (2 ^ 47))

/-- **The start state of Doppio's model** for the process `x`: the stack pointer and the readable memory of `x`, and
the entry address of the binary. All other registers and the flags are zero, as Linux leaves them. -/
noncomputable def start (x : ProcessImage) : Proc where
  m := ⟨{ regs := { rsp := .ofBitVec (x.regs.gpr.get .rsp) }, dmem := startMemory x }, Int64.ofNat binary.entry⟩
  input := none

/-- The command line, as Doppio writes it. -/
def arguments (launch : Launch) : List (List UInt8) := launch.args.map (·.map UInt8.ofBitVec)

theorem byteAt_low (l : x.Valid boot doppioFile launch) {la : Nat} {b : Byte} (held : x.byteAt la = some b) :
    la < 2 ^ 47 := by
  obtain ⟨a, found, -⟩ := Option.map_eq_some_iff.1 held
  obtain ⟨m, mapped, -⟩ := mapping_of found
  obtain ⟨y, page, -⟩ := Option.map_eq_some_iff.1 mapped
  have := l.low (la / pageBytes) (by rw [page]; rfl)
  unfold pageBytes userPages at this
  omega

/-- **The memory of the start state** is what the process can read. -/
theorem start_get (l : x.Valid boot doppioFile launch) (la : BitVec 64) :
    (start x).m.data.dmem[la]? = (x.byteAt la.toNat).map UInt8.ofBitVec := by
  refine (Classical.choose_spec (exists_memory x.byteAt (2 ^ 47)) la).trans ?_
  split
  · rfl
  · rename_i high
    cases e : x.byteAt la.toNat with
    | none => rfl
    | some b => exact absurd (byteAt_low l e) high

theorem start_mem (l : x.Valid boot doppioFile launch) {la : BitVec 64} :
    la ∈ (start x).m.data.dmem ↔ (x.pages.space.lookup .read la.toNat).isSome := by
  rw [← Std.ExtHashMap.isSome_getElem?_iff_mem, start_get l, Option.isSome_map]
  exact Bool.eq_iff_iff.1 Option.isSome_map

/-! ## The file in memory -/

theorem image_doppio (l : x.Valid boot doppioFile launch) :
    x.program.file = doppioFile ∧ x.program.elf = doppioElf ∧ x.program.base = 0 ∧ x.interpreter = none := by
  have elf : x.program.elf = doppioElf := (Option.some.inj (doppio_parsed.symm.trans l.parsed.2)).symm
  refine ⟨l.parsed.1, elf, l.placed.2 (elf ▸ rfl), ?_⟩
  have linked := l.interpreter
  cases e : x.interpreter with
  | none => rfl
  | some i =>
    rw [e, elf] at linked
    exact absurd linked.1 Bool.false_ne_true

/-- A byte of a segment: its page, its value, and that it lies below the stack. -/
theorem segment_at (l : x.Valid boot doppioFile launch) {g : Doppio.Segment} (member : g ∈ binary.loaded) {i : Nat}
    (small : i < g.memsz) : x.MappedAs (g.addr + i) false (g.flags % 2 == 1) ∧
      x.byteAt (g.addr + i) = some (BitVec.ofNat 8 (binary.byte (g.offset + i))) ∧
      g.addr + i < x.stackLow * pageBytes := by
  have ⟨file, elf, base, _⟩ := image_doppio l
  have ⟨frame, mapped, held, low⟩ := l.segments (loadedAs g) (g.addr + i) (elf ▸ loadedAs_mem member)
    (loadedAs_contains small)
  rw [base, Nat.zero_add] at mapped held low
  refine ⟨⟨frame, mapped⟩, ?_, low⟩
  have found : x.pages.space.lookup .read (g.addr + i) =
      some (frame * pageBytes + (g.addr + i) % pageBytes) :=
    lookup_of (m := UserPage.promised ⟨frame, true, false, g.flags % 2 == 1, .normal⟩)
      (congrArg (Option.map _) mapped) rfl
  rw [ProcessImage.byteAt, found, Option.map_some, held, file, loadedAs_byte member]

theorem image_below (l : x.Valid boot doppioFile launch) {la : Nat} (inside : binary.image la) :
    la < x.stackLow * pageBytes ∧ (x.pages.space.lookup .read la).isSome := by
  obtain ⟨g, member, low, high⟩ := inside
  have ⟨_, held, below⟩ := segment_at l member (i := la - g.addr) (by omega)
  rw [show g.addr + (la - g.addr) = la by omega] at held below
  obtain ⟨a, found, -⟩ := Option.map_eq_some_iff.1 held
  exact ⟨below, by rw [found]; rfl⟩

/-! ## The stack -/

/-- With the usual limit on the stack (8 MiB) or a higher one, up to 15,000 strings in the command line and the
environment leave the 8 bytes mapped, however long they are. -/
theorem room_of_few (valid : launch.valid) (limit : 2 ^ 23 ≤ launch.stackLimit.toNat)
    (few : (launch.args ++ launch.env).length ≤ 15000) : 8 ≤ launch.stackBytes := by
  simp only [Launch.valid, Launch.argsFit, Bool.and_eq_true, leb_iff, ltb_iff] at valid
  have ⟨fit, aux⟩ := valid.1.1.1.1.1.2
  have most : launch.argRoom ≤ 2 ^ 23 / 4 * 3 := by
    unfold Launch.argRoom ARG_MAX
    dsimp only
    have : STK_LIM.toNat = 2 ^ 23 := rfl
    split <;> omega
  have keys : loaderAuxKeys.length = 11 := rfl
  unfold Launch.stackBytes Launch.mappedPages Launch.aboveRsp pagesFor pageBytes stackExpand stackJitter
  unfold auxvEntries at aux
  omega

/-- The 8 bytes below the stack pointer, as numbers. -/
theorem near_rsp (l : x.Valid boot doppioFile launch) (room : 8 ≤ launch.stackBytes) {la : BitVec 64}
    (near : (la - (x.regs.gpr.get .rsp - 8#64)).toNat < 8) :
    x.rsp - 8 ≤ la.toNat ∧ la.toNat < x.rsp ∧ x.stackLow * pageBytes ≤ la.toNat := by
  have above := l.stackAbove
  have size := l.stackSize
  have rsp : BitVec.toNat (x.regs.gpr.get .rsp) = x.rsp := rfl
  unfold Launch.stackBytes at room
  unfold pageBytes at *
  have := la.isLt
  have := (x.regs.gpr.get .rsp).isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, rsp, show (8#64).toNat = 8 from rfl] at near
  rw [rsp] at this
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- What Rattle says of the stack, for the memory of the start state. -/
theorem holds_at (l : x.Valid boot doppioFile launch) {a o : Nat} {bytes : List Byte} {part : List UInt8}
    (held : ByteView.Contains (fun a => if a.toNat <ᵇ x.stackTop then x.byteAt a.toNat else none) a bytes)
    (inside : ∀ j (h : j < part.length), bytes[o + j]? = some part[j].toBitVec) :
    HasAt (start x).m.data.dmem (BitVec.ofNat 64 (a + o)) part := by
  intro j small
  have byte := inside j small
  have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 byte
  have seen := (held.2 (o + j) within).trans byte
  dsimp only at seen
  split at seen
  · rw [← BitVec.ofNat_add, Nat.add_assoc, start_get l, seen]
    rfl
  · cases seen

theorem word_at {ws : List Byte} {o : Nat} (v : BitVec 64)
    (h : ∀ j, j < 8 → ws[o + j]? = (Bits.toBytes v)[j]?) (j : Nat) (small : j < (Int.toBytes 8 v.toInt).length) :
    ws[o + j]? = some (Int.toBytes 8 v.toInt)[j].toBitVec := by
  rw [h j (by rwa [Int.toBytes_length] at small), ← toBytes_same, List.getElem?_map, List.getElem?_eq_getElem small]
  rfl

/-- **The command line** is where Doppio's contract expects it. -/
theorem start_args (l : x.Valid boot doppioFile launch) (room : 8 ≤ launch.stackBytes) :
    ArgsAt (start x).m.data.dmem (x.regs.gpr.get .rsp) (arguments launch) := by
  obtain ⟨layout, laid⟩ := l.argBlock
  have long := argBlock_long (a := layout.stringsAddr) (args := launch.args) (env := launch.env) (auxv := x.auxv)
  have fits := laid.holdsArgBlock.1
  have first := laid.argBlockFirst
  have last := laid.stringsLast
  have count : (arguments launch).length = launch.args.length := List.length_map _
  have rsp : BitVec.ofNat 64 (x.regs.gpr.get .rsp).toNat = x.regs.gpr.get .rsp := by simp
  refine ⟨by rw [count]; show Bits.toNat _ + _ ≤ _; omega, ?_, fun i small => ?_⟩
  · rw [count]
    have := holds_at l (o := 0) laid.holdsArgBlock
      (word_at (BitVec.ofNat 64 launch.args.length) fun j small => by
        rw [Nat.zero_add]; exact argBlock_count small)
    rw [Nat.add_zero, rsp] at this
    have small : (BitVec.ofNat 64 launch.args.length).toNat = launch.args.length := Nat.mod_eq_of_lt (by omega)
    rwa [BitVec.toInt_eq_toNat_of_lt (by omega), small] at this
  rw [count] at small
  have all : i < (launch.args ++ launch.env ++ [launch.path]).length := by simp; omega
  have the : (launch.args ++ launch.env ++ [launch.path])[i] = launch.args[i] := by
    simp [List.getElem_append_left, small]
  have offset : offsetOf (launch.args ++ launch.env ++ [launch.path]) i = offsetOf launch.args i := by
    unfold offsetOf
    rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt small)]
  have string := fun j => cStrings_get (j := j) all
  rw [the, offset] at string
  have ends : offsetOf launch.args i + launch.args[i].length <
      (Stack.cStrings (launch.args ++ launch.env ++ [launch.path])).length := by
    have := string launch.args[i].length (Nat.lt_succ_self _)
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at this
    exact (List.getElem?_eq_some_iff.1 this).1
  have inside := laid.holdsStrings.1
  have there : (BitVec.ofNat 64 (layout.stringsAddr + offsetOf launch.args i)).toNat =
      layout.stringsAddr + offsetOf launch.args i := Nat.mod_eq_of_lt (by omega)
  have arg : (arguments launch)[i] = launch.args[i].map UInt8.ofBitVec := List.getElem_map _
  have size : (arguments launch)[i].length = launch.args[i].length := by rw [arg, List.length_map]
  refine ⟨BitVec.ofNat 64 (layout.stringsAddr + offsetOf launch.args i), ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have := holds_at l (o := 8 + 8 * i) laid.holdsArgBlock (word_at _ fun j => argBlock_pointer small)
    rwa [BitVec.ofNat_add, rsp] at this
  · refine holds_at l laid.holdsStrings fun j short => ?_
    rw [arg, List.length_append, List.length_map, List.length_singleton] at short
    rw [string j short]
    simp only [arg]
    by_cases more : j < launch.args[i].length
    · rw [List.getElem?_append_left more, List.getElem?_eq_getElem more]
      rw [List.getElem_append_left (by rwa [List.length_map]), List.getElem_map]
    · obtain rfl : j = launch.args[i].length := by omega
      simp
  · rw [arg]
    intro zero
    obtain ⟨b, member, e⟩ := List.mem_map.1 zero
    have none := laid.noZeroByte launch.args[i] (by simp)
    have : b = 0#8 := congrArg UInt8.toBitVec e
    rw [this] at member
    exact absurd (List.contains_iff_mem.2 member) (by rw [none]; exact Bool.false_ne_true)
  · rw [there, size]
    omega
  · intro zero
    have := congrArg BitVec.toNat zero
    rw [there] at this
    have : (0#64).toNat = 0 := rfl
    omega
  · intro la close near
    have ⟨_, below, _⟩ := near_rsp l room near
    have : Bits.toNat (x.regs.gpr.get .rsp) = x.rsp := rfl
    rw [BitVec.toNat_sub, there, size] at close
    have := la.isLt
    omega

/-! ## `Entry` -/

/-- **Rattle's `execve` starts Doppio's binary in a state that Doppio's contract describes.** -/
theorem start_entry (l : x.Valid boot doppioFile launch) (room : 8 ≤ launch.stackBytes) :
    Entry binary (arguments launch) (start x) where
  pc := rfl
  df := rfl
  loaded g member i small := by
    have ⟨same, _⟩ := segment_sizes member
    have ⟨⟨_, page⟩, held, _⟩ := segment_at l member small
    have low := byteAt_low l held
    rw [start_get l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), held, if_pos (same ▸ small)]
    rfl
  aligned := by
    obtain ⟨layout, laid⟩ := l.argBlock
    exact laid.aligned
  stack la near := by
    have ⟨low, high, inside⟩ := near_rsp l room near
    have ⟨frame, mapped⟩ := slot_mapped l room low high
    refine ⟨(start_mem l).2 ?_, fun image => ?_⟩
    · rw [lookup_of (space := x.pages.space) (kind := .read) (congrArg (Option.map UserPage.promised) mapped) rfl]
      rfl
    · have := (image_below l image).1
      omega
  args := start_args l room
  input := rfl

/-! ## From Rattle's proof of its demo -/

theorem entry_plain {entry : Nat} {u : UserRegs} (e : EntryRegs entry u) : Plain u :=
  ⟨e.cs ▸ rfl, e.systemFlags ▸ rfl, e.systemFlags ▸ rfl, e.pkru, e.data.1, e.data.2.1 ▸ by decide⟩

/-- The thread that `execve` leaves is the only one, and sees the memory that the loader wrote. -/
theorem alone_start {ω : Type} (rights : Footprint) (world : ω) :
    Alone rights ⟨x.machine boot launch, world, []⟩ 0 ⟨x.state boot launch, x.contents, []⟩ where
  others _ other := Threads.get_past (Nat.pos_of_ne_zero other)
  kernel := rfl
  trace := rfl
  running := rfl
  mem := ⟨fun _ _ => rfl, nofun, fun _ _ => rfl, nofun⟩

/-! ## The thread at the start -/

theorem quiet_start (exits : launch.seccomp.Passes .exit_group) : Quiet (x.state boot launch) 0 :=
  ⟨rfl, rfl, rfl, rfl, nofun, rfl, rfl, rfl, exits⟩

/-- The code of the binary, which the thread may run and nobody may write. -/
theorem code_start (l : x.Valid boot doppioFile launch) (apart : x.pages.space.Apart) :
    ∀ g ∈ code, PointsTo x.pages.space (rights x.pages.space) x.contents .execute g.1 g.2 := by
  have one : ∀ g ∈ binary.loaded, g.flags % 2 = 1 → PointsTo x.pages.space (rights x.pages.space) x.contents
      .execute (contents (g.section binary)).1 (contents (g.section binary)).2 := by
    intro g member runs
    refine ⟨fun k b at_k => ?_⟩
    have ⟨small, value⟩ := List.getElem?_eq_some_iff.1 at_k
    simp only [contents, Doppio.Bytes.Section.bytes, Doppio.File.bytes, List.length_map, List.length_range,
      Doppio.Segment.section, List.getElem_map, List.getElem_range, Nat.add_zero] at small value
    have ⟨⟨frame, mapped⟩, held, _⟩ := segment_at l member (i := k) ((segment_sizes member).1 ▸ small)
    have page : x.pages.space.get ((g.addr + k) / pageBytes) = _ := congrArg (Option.map UserPage.promised) mapped
    have found := lookup_of (kind := .execute) page (by simp [UserPage.promised, Mapping.allows, runs])
    have read := lookup_of (kind := .read) page rfl
    refine ⟨_, found, ?_, ⟨⟨_, found⟩, fun la' found' => ?_⟩⟩
    · rw [ProcessImage.byteAt, read] at held
      exact (Option.some.inj held).trans value
    · cases apart _ _ _ _ _ found found'
      have ⟨m, mapped', allowed, _⟩ := mapping_of found'
      cases page.symm.trans mapped'
      exact absurd allowed (by simp [UserPage.promised, Mapping.allows])
  intro g member
  simp only [code, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact one startTextSegment (by rw [binary_loaded]; simp) rfl
  · exact one textSegment (by rw [binary_loaded]; simp) rfl

/-- **The memory of the two start states agrees**, and the process may write the 8 bytes below the stack pointer. -/
theorem memory_start (l : x.Valid boot doppioFile launch) (apart : x.pages.space.Apart)
    (room : 8 ≤ launch.stackBytes) {s : WpEnv} (space : s.space = x.pages.space)
    (footprint : s.footprint = rights x.pages.space) :
    MemRel s (fun la => Doppio.Writable (start x) la.toNat) (start x).m.data.dmem x.contents where
  low la held := by
    obtain ⟨a, found⟩ := Option.isSome_iff_exists.1 ((start_mem l).1 held)
    exact byteAt_low l (b := x.contents.get a) (by rw [ProcessImage.byteAt, found]; rfl)
  read la b held := by
    rw [start_get l] at held
    obtain ⟨c, seen, rfl⟩ := Option.map_eq_some_iff.1 held
    obtain ⟨a, found, value⟩ := Option.map_eq_some_iff.1 seen
    exact ⟨a, space ▸ found, footprint ▸ trivial, value⟩
  write la held writable := by
    have same : BitVec.ofNat 64 la.toNat = la := by simp
    rcases writable with own | near
    · unfold Doppio.Own at own
      rw [same] at own
      exact absurd held own
    · unfold Doppio.Slot at near
      rw [same] at near
      have ⟨low, high, _⟩ := near_rsp l room near
      have ⟨frame, mapped⟩ := slot_mapped l room low high
      have page := congrArg (Option.map UserPage.promised) mapped
      have found := lookup_of (space := x.pages.space) (kind := .write) page rfl
      rw [space, footprint]
      exact ⟨_, lookup_of (kind := .read) page rfl, found, fun runs => runs.2 _ found⟩

/-! ## `Here` -/

section
variable {ω : Type}
universe w

/-- What stays as the loader left it: `Base` for the start state. -/
noncomputable def startBase (l : x.Valid boot doppioFile launch) (well : WellFormed (x.machine boot launch))
    (output : 1 ∈ launch.descriptors ∧ 2 ∈ launch.descriptors) : Base binary (start x) :=
  baseOf l well (fun _ => (start_mem l).2) (fun la inside => by
    have there := (image_below l inside).2
    obtain ⟨a, found⟩ := Option.isSome_iff_exists.1 there
    exact ⟨byteAt_low l (b := x.contents.get a) (by rw [ProcessImage.byteAt, found]; rfl), there⟩) output

/-- **The process that Rattle's `execve` makes from Doppio's binary agrees with the start state**, and the invariant of
the kernel holds of it. The launch must let the six calls pass, have descriptors 1 and 2 open, map the 8 bytes below the
stack pointer (`room`) and not ask for the optional promises about descriptors and users. -/
theorem start_here (l : x.Valid boot doppioFile launch) (well : WellFormed (x.machine boot launch))
    (output : 1 ∈ launch.descriptors ∧ 2 ∈ launch.descriptors) (room : 8 ≤ launch.stackBytes)
    (passes : ∀ c ∈ .exit_group :: doppioCalls, launch.seccomp.Passes c)
    (loose : launch.lowestFds = false ∧ launch.fdLimit = none ∧ launch.keepsIds = false)
    (waits : Prop) (subset : InstrSet) (config : UserConfig) (scope : Scope) (W : World interface ω) (side : Side) :
    Here ((surroundings.{w} (startBase l well output) (arguments launch) waits code subset config scope W).setup
      binary (arguments launch) (start x) side) (start x) x.regs ⟨x.state boot launch, x.contents, []⟩ where
  plain := entry_plain l.regs
  quiet := quiet_start (passes _ (.head _))
  apart := space_apart well rfl
  gpr r := by
    cases r <;> first | rfl | exact l.regs.zeroed _ nofun
  flags := l.regs.flags
  mem _ space footprint := memory_start l (space_apart well rfl) room space footprint
  rip := by
    have ⟨_, elf, base, static⟩ := image_doppio l
    have rip := l.regs.rip
    rw [static, Option.getD_none, Image.entry, elf, base] at rip
    refine rip.trans ?_
    show _ = (Int64.ofNat binary.entry).toBitVec
    rw [binary_entry]
    rfl
  code := code_start l (space_apart well rfl)
  link := linked_start l well _ _ output (fun c member => passes c (.tail _ member)) loose
end

end Agree
