module

public import Agree.Instr.Accept
public import Agree.Decode.Prefix
public import Agree.Decode.Tree
public import Agree.Bsrl.Check

/-!
# The sweep: one visit to every instruction of a section

`Boundary s o` says that Doppio's decoder, started at the front of the section `s`, begins an instruction at the
offset `o`. Lean's kernel evaluates `sweep`, which goes through a section instruction by instruction and checks each
(`checks`):

* its bytes are in the table of strings that both decoders read alike (`Agree/Decode/Table.lean`);
* the instruction files treat the form of its operands, and it jumps to low addresses only (`accepts`);
* it does not lead into the guard of a `bsrl` from outside (`Bsrl.leads`).

`Walk.all` turns this into a statement about every `Boundary` of the section. `Agree/Sweep/Swept.lean` has it for the
binary.
-/

@[expose] public section
namespace Agree.Decode
open X86 Doppio.Bytes

/-- Reading the section from its front with `Doppio.Bytes.decode`, an instruction begins at `o`. -/
inductive Boundary (s : Section) : Nat → Prop
  | front : Boundary s 0
  | next {o n : Nat} {d : Decoded} : Boundary s o → o < s.size →
      Doppio.Bytes.decode (s.bytes o 15) = some (d, n) → Boundary s (o + n)

/-- **What the sweep shows of the instruction at the offset `o`**: Doppio's decoder reads `d` from `n` bytes, and the
three checks hold. -/
structure Passed (s : Section) (o : Nat) (d : Decoded) (n : Nat) : Prop where
  reads : Doppio.Bytes.decode (s.bytes o 15) = some (d, n)
  known : Agrees (s.bytes o n)
  accepted : accepts (s.at (o + n)) d = true
  leads : Bsrl.leads d n (s.addr + (o + n)) = true

/-- From one offset to another there is instruction after instruction, and each has passed. -/
inductive Walk (s : Section) : Nat → Nat → Prop
  | here (o : Nat) : Walk s o o
  | next {o n e : Nat} {d : Decoded} : Passed s o d n → Walk s (o + n) e → Walk s o e

theorem Walk.append {s : Section} {o m e : Nat} (h : Walk s o m) (h' : Walk s m e) : Walk s o e := by
  induction h with
  | here => exact h'
  | next ok _ ih => exact .next ok (ih h')

theorem Walk.le {s : Section} {o e : Nat} (h : Walk s o e) : o ≤ e := by
  induction h with
  | here => exact Nat.le_refl _
  | next _ _ ih => omega

/-- **A walk through the whole section meets every instruction of it.** -/
theorem Walk.all {s : Section} (h : Walk s 0 s.size) {o : Nat} (b : Boundary s o) (lt : o < s.size) :
    ∃ d n, Passed s o d n ∧ o + n ≤ s.size := by
  have rest : ∀ {o}, Boundary s o → Walk s o s.size ∨ s.size ≤ o := by
    intro o b
    induction b with
    | front => exact .inl h
    | next _ lt e ih =>
      rcases ih with ih | ih
      · cases ih with
        | here => exact absurd lt (Nat.lt_irrefl _)
        | next ok rest =>
          cases ok.reads.symm.trans e
          exact .inl rest
      · omega
  rcases rest b with rest | le
  · cases rest with
    | here => exact absurd lt (Nat.lt_irrefl _)
    | next ok rest => exact ⟨_, _, ok, rest.le⟩
  · omega

/-! ## The evaluation -/

/-- The first `n` bytes of the number `N` as the table writes them: `n` stands above 15 bytes. -/
def key (N n : Nat) : Nat := Nat.add (Nat.mod N (Nat.pow 2 (Nat.mul 8 n))) (Nat.mul n (2 ^ 120))

/-- The three checks of an instruction `d` of `n` bytes at the front of `N`, which ends at the address `a`. -/
def checks (t : Tree) (N : Nat) (d : Decoded) (n a : Nat) : Bool :=
  force (key N n) t.has && (accepts (Int64.ofNat a) d && Bsrl.leads d n a)

/-- The number `N` holds the bytes from the offset `o` on, in a section at the address `addr`. Goes through the
instructions up to the offset `stop`. `force` has the kernel compute a number before it goes on. -/
def sweep (t : Tree) (addr stop : Nat) : (fuel : Nat) → (N o : Nat) → Bool
  | 0, _, _ => false
  | fuel + 1, N, o =>
    bif Nat.beq o stop then true else
    force (Nat.mod N (2 ^ 120)) fun front =>
    match Doppio.Bytes.decode (leBytes 15 front) with
    | none => false
    | some (d, n) =>
      force n fun n => force (Nat.add o n) fun o' => force (Nat.add addr o') fun a =>
      Nat.ble o' stop && (checks t front d n a &&
        force (Nat.shiftRight N (Nat.mul 8 n)) fun N' => sweep t addr stop fuel N' o')

/-- The sweep of a stretch of a section, from the offset `o` to the offset `e`. -/
def stretch (t : Tree) (s : Section) (o e : Nat) : Bool :=
  Nat.ble o e && (Nat.ble (s.offset + e + 15) s.file.size &&
    sweep t s.addr e (Nat.sub e o + 1) (s.window o (Nat.sub (Nat.add e 15) o)) o)

/-! ## What it shows -/

/-- The bytes of the number `N`, `m` of them, are the bytes of the section from the offset `o` on. -/
def Holds (s : Section) (o m N : Nat) : Prop := ∀ j, j < m → N / 256 ^ j % 256 = s.byte (o + j)

theorem pow256 (n : Nat) : 2 ^ (8 * n) = 256 ^ n := by rw [Nat.pow_mul]

/-- The first `n` bytes, from a number that has only the first `c` of them and something else above. -/
theorem Holds.low {s : Section} {o m N n : Nat} (h : Holds s o m N) (le : n ≤ m) (r : Nat) (c : Nat)
    (c' : n ≤ c) : leBytes n (N % 256 ^ c + r * 256 ^ c) = s.bytes o n := by
  refine leBytes_eq_bytes fun j lt => ?_
  rw [← h j (by omega), show c = j + (c - j) by omega, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm r, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.mod_mul_right_div_self, show c - j = (c - j - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc,
    Nat.add_mul_mod_self_right, Nat.mod_mul_left_mod]

theorem Holds.front {s : Section} {o m N : Nat} (h : Holds s o m N) (le : 15 ≤ m) : Holds s o 15 (N % 2 ^ 120) := by
  intro j lt
  rw [← h j (by omega), show (2 : Nat) ^ 120 = 256 ^ j * (256 ^ (14 - j) * 256) by
    rw [← Nat.pow_succ, ← Nat.pow_add, show j + (14 - j).succ = 15 by omega], Nat.mod_mul_right_div_self,
    Nat.mod_mul_left_mod]

theorem Holds.shift {s : Section} {o m N n : Nat} (h : Holds s o m N) (le : n ≤ m) :
    Holds s (o + n) (m - n) (N >>> (8 * n)) := by
  intro j lt
  rw [Nat.shiftRight_eq_div_pow, pow256, Nat.div_div_eq_div_mul, ← Nat.pow_add, h (n + j) (by omega),
    Nat.add_assoc]

theorem unkey_key {s : Section} {o N n : Nat} (h : Holds s o 15 N) (le : n ≤ 15) :
    unkey (key N n) = s.bytes o n := by
  show unkey (N % 2 ^ (8 * n) + n * 2 ^ 120) = _
  have whole : (2 : Nat) ^ 120 = 256 ^ (15 - n) * 256 ^ n := by
    rw [← Nat.pow_add, show 15 - n + n = 15 by omega]
  have small : N % 2 ^ (8 * n) < 2 ^ 120 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold unkey
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.zero_add,
    pow256, whole, ← Nat.mul_assoc]
  exact h.low le _ _ (Nat.le_refl _)

theorem bytes_append (s : Section) (o m n : Nat) :
    s.bytes o (m + n) = s.bytes o m ++ s.bytes (o + m) n := by
  unfold Section.bytes Doppio.File.bytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  show _ = s.file.byte _
  rw [Function.comp_apply]; congr 1; omega

theorem bytes_length (s : Section) (o n : Nat) : (s.bytes o n).length = n := by
  unfold Section.bytes Doppio.File.bytes
  rw [List.length_map, List.length_range]

section
variable {s : Section} {t : Tree} (ok : t.All fun k => Agrees (unkey k))
include ok

/-- **What the sweep finds.** -/
theorem Walk.of_sweep {stop : Nat} : ∀ {fuel N o m : Nat}, Holds s o m N → o ≤ stop → stop + 15 ≤ o + m →
    sweep t s.addr stop fuel N o = true → Walk s o stop
  | fuel + 1, N, o, m, hold, le, room, h => by
    simp only [sweep, force_eq] at h
    cases last : Nat.beq o stop with
    | true => exact Nat.eq_of_beq_eq_true last ▸ .here _
    | false =>
      have front : Holds s o 15 (Nat.mod N (2 ^ 120)) := hold.front (by omega)
      have read : leBytes 15 (Nat.mod N (2 ^ 120)) = s.bytes o 15 := leBytes_eq_bytes front
      rw [last, Bool.cond_false, read] at h
      split at h
      · cases h
      rename_i d n dec
      simp only [checks, force_eq, Bool.and_eq_true] at h
      obtain ⟨inside, ⟨has, accepted, leads⟩, rest⟩ := h
      have inside : o + n ≤ stop := Nat.le_of_ble_eq_true inside
      have size : n ≤ 15 := bytes_length s o 15 ▸ (Doppio.Bytes.decode_pos dec).2
      have known := ok.get has
      rw [unkey_key front size] at known
      exact .next ⟨dec, known, accepted, leads⟩
        (Walk.of_sweep (hold.shift (by omega)) inside (by omega) rest)

theorem Walk.of_stretch (wf : s.file.WF) {o e : Nat} (h : stretch t s o e = true) : Walk s o e := by
  simp only [stretch, Bool.and_eq_true] at h
  obtain ⟨le, room, h⟩ := h
  have le := Nat.le_of_ble_eq_true le
  have room := Nat.le_of_ble_eq_true room
  exact Walk.of_sweep ok (m := e + 15 - o) (fun j lt => s.window_byte wf lt (by omega)) le (by omega) h

end

/-- Both decoders read the instruction alike: `Decodes cpu bytes i` is what Rattle's proofs about programs ask of the
bytes of an instruction. -/
theorem Passed.decodes {s : Section} {o n : Nat} {d : Decoded} (h : Passed s o d n) :
    ∃ i, translate d = some i ∧ ∀ cpu : CpuModel, cpu.has .cmov = true →
      X86.User.Decodes cpu ((s.bytes o n).map (BitVec.ofNat 8)) i := by
  obtain ⟨d', i, dec, same, all⟩ := h.known
  have le : n ≤ 15 := bytes_length s o 15 ▸ (Doppio.Bytes.decode_pos h.reads).2
  have dec := decode_append dec (s.bytes (o + n) (15 - n))
  rw [← bytes_append, show n + (15 - n) = 15 by omega, h.reads, bytes_length] at dec
  cases dec
  exact ⟨i, same, fun cpu has apx => all cpu apx has⟩

end Agree.Decode
