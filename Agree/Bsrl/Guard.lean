module

public import Agree.Bsrl.Flow
public import Doppio.Bytes.Binary.Data

/-!
# The four guards

Each `bsrl` of the binary ends the same six instructions:
`andl $0x80808080, %edx; je; testb %al, %al; je; bswapl %edx; bsrl %edx, %ecx`. So the first `je` leaves the guard if
`%edx` is zero, and nothing after it makes `%edx` zero (`guard_step`).
-/

open Kraken.X64 Doppio
open Doppio.Bytes hiding step
open ConLecheX86.Start (Proc)

@[expose] public section
namespace Bsrl

/-- The source of the `bsrl`. -/
def edx (p : Proc) : BitVec 32 := p.m.data.regs.get (.low .rdx .W32)

def addr (a : Nat) : Int64 := Int64.ofNat a

/-- What the bytes of the binary say at the six addresses of a guard; `d1`, `d2` are the distances of its two jumps.
-/
def GuardAt (w : Window) (d1 d2 : Int64) : Prop :=
  binary.fetch (addr w.and) =
    some (.instr (.regular .W64 .W32 (.and (.reg (.low .rdx .W32)) (.imm (.int64 0x80808080)))), addr w.je1) ∧
  binary.fetch (addr w.je1) = some (.jcc .z d1, addr w.test) ∧
  binary.fetch (addr w.test) =
    some (.instr (.regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rax .W8))))), addr w.je2) ∧
  binary.fetch (addr w.je2) = some (.jcc .z d2, addr w.bswap) ∧
  binary.fetch (addr w.bswap) = some (.instr (.regular .W64 .W32 (.bswap (.low .rdx .W32))), addr w.bsr) ∧
  binary.fetch (addr w.bsr) =
    some (.instr (.regular .W64 .W32 (.bsr (.low .rcx .W32) (.reg (.low .rdx .W32)))), addr w.after) ∧
  arriveN (addr w.test + d1).toBitVec.toNat = true ∧ arriveN (addr w.bswap + d2).toBitVec.toNat = true ∧
  arriveN (addr w.after).toBitVec.toNat = true

instance (w : Window) (d1 d2 : Int64) : Decidable (GuardAt w d1 d2) := by unfold GuardAt; infer_instance

theorem guards : ∀ w ∈ windows, ∃ d1 d2, GuardAt w d1 d2 := by
  intro w hw
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨0x10f, 0x278, by decide +kernel⟩
  · exact ⟨0xa6, 0x1fe, by decide +kernel⟩
  · exact ⟨0xe1, 0xf0, by decide +kernel⟩
  · exact ⟨0x78, 0x7e, by decide +kernel⟩

/-- The last instruction of a guard is `bsrl %edx, %ecx`. -/
theorem guard_bsr {w : Window} (hw : w ∈ windows) : ∃ next, binary.fetch (addr w.bsr) =
    some (.instr (.regular .W64 .W32 (.bsr (.low .rcx .W32) (.reg (.low .rdx .W32)))), next) :=
  have ⟨_, _, _, _, _, _, _, at_, _⟩ := guards w hw
  ⟨_, at_⟩

/-- **The state inside a guard**, after its `andl`: `ZF` says whether `%edx` is zero, and past the first `je` it is
not. -/
def Inside (w : Window) (p : Proc) : Prop :=
  (p.m.pc = addr w.je1 ∧ p.m.data.status.zf = (edx p == 0)) ∨
  ((p.m.pc = addr w.test ∨ p.m.pc = addr w.je2 ∨ p.m.pc = addr w.bswap ∨ p.m.pc = addr w.bsr) ∧ edx p ≠ 0)

theorem get_set32 (s : Reg64s) (r : Reg64) (v : BitVec 32) :
    (s.set (.low r .W32) v).get (.low r .W32) = v := by
  cases r <;>
    simp [Reg64s.set, Reg64s.get, Reg64s.set64, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop,
      Width.bits] <;>
    (apply BitVec.eq_of_toNat_eq; simp; omega)

theorem ap {n m : Nat} {x : BitVec n} {y : BitVec m} (e : x ++ y = 0) : x = 0 ∧ y = 0 := by
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq] at e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod] at e
  have hp := Nat.two_pow_pos m
  have hx : x.toNat = 0 := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact h
    · have := Nat.mul_pos h hp; omega
  exact ⟨BitVec.eq_of_toNat_eq (by simpa using hx), BitVec.eq_of_toNat_eq (by simp; omega)⟩

/-- Reversing the four bytes of a number that is not zero does not give zero. -/
theorem bswap_ne {a : BitVec 32} (h : a ≠ 0) :
    ((a.take 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.drop 24).setWidth 32 : BitVec 32) ≠ 0 := by
  intro h0
  apply h
  have h0 : (a.take 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.drop 24 : BitVec 32) = 0 := by
    rw [← h0]; exact (BitVec.setWidth_eq _).symm
  obtain ⟨h1, e4⟩ := ap h0
  obtain ⟨h2, e3⟩ := ap h1
  obtain ⟨e1, e2⟩ := ap h2
  replace e1 := congrArg BitVec.toNat e1
  replace e2 := congrArg BitVec.toNat e2
  replace e3 := congrArg BitVec.toNat e3
  replace e4 := congrArg BitVec.toNat e4
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take, BitVec.drop, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at e1 e2 e3 e4
  have := a.isLt
  show a.toNat = 0
  omega

/-- `and` with an immediate leaves in `ZF` whether its result is zero, and the result in its register. -/
theorem and_post [Kraken.Labels] [AddressSize] (c : ConstExpr) (r : Std.Rco Int64) (s : MachineData) (next : Int64)
    (jmp : Int64 → MachineData → Effects) (P : MachineState → Prop)
    (h : ∀ s' : MachineData, s'.status.zf = (s'.regs.get (.low .rdx .W32) == (0 : BitVec 32)) → P ⟨s', next⟩) :
    ((Operation.and (.reg (.low .rdx .W32)) (.imm c)).interp r s (fun d => .done ⟨d, next⟩) jmp).All P := by
  intro af
  refine h _ ?_
  exact (congrArg (fun v : BitVec 32 => v == 0) (get_set32 s.regs .rdx _)).symm

/-- **From the `andl` on, a guard is left or its state is the one of `Inside`**: a step from the `andl`, or from a
state `Inside` the guard, ends `Inside` it or at an address outside all four guards. No hypothesis on the rest of the
run. -/
theorem guard_step {w : Window} (hw : w ∈ windows) {p : Proc} (hp : p.m.pc = addr w.and ∨ Inside w p) :
    step binary p fun q => Inside w q ∨ Arrive q.m.pc := by
  obtain ⟨d1, d2, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := guards w hw
  unfold step
  rcases hp with hp | ⟨hp, hz⟩ | ⟨hp | hp | hp | hp, hz⟩
  · rw [hp, g1]
    letI := noLabels
    letI : AddressSize := ⟨.W64⟩
    exact and_post _ _ _ _ (fun target data => .done ⟨data, target⟩) (fun m => Inside w ⟨m, p.input⟩ ∨ Arrive m.pc)
      fun s' hs' => .inl (.inl ⟨rfl, hs'⟩)
  · rw [hp, g2]
    dsimp only
    simp only [CondCode.interp, hz]
    by_cases e : edx p = 0
    · rw [ite_eq_left (by simp [e])]
      exact .inr g7
    · rw [ite_eq_right (by simpa using e)]
      exact .inl (.inr ⟨.inl rfl, e⟩)
  · rw [hp, g3]
    intro af
    exact .inl (.inr ⟨.inr (.inl rfl), hz⟩)
  · rw [hp, g4]
    dsimp only
    by_cases e : CondCode.interp .z p.m.data.status = true
    · rw [ite_eq_left e]
      exact .inr g8
    · rw [ite_eq_right e]
      exact .inl (.inr ⟨.inr (.inr (.inl rfl)), hz⟩)
  · rw [hp, g5]
    refine .inl (.inr ⟨.inr (.inr (.inr rfl)), ?_⟩)
    simp only [edx]
    erw [get_set32]
    exact bswap_ne hz
  · rw [hp, g6]
    intro st
    exact .inr g9

end Bsrl
