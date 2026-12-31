module

public import X86User.Linux.Execve.Loaded

/-!
# The 8 bytes below the first stack pointer

Doppio's `Entry` says that these 8 bytes are mapped, "or Linux maps them at the first access". Its
start code stores return addresses there. In Rattle's model of `execve` they are mapped unless the
arguments and the environment have very many pointers (`slot_mapped`). Otherwise the stack pointer
may be at the start of the lowest page of the stack, and the bytes are then not mapped
(`slot_unmapped`); the first `call` grows the stack.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux

variable {x : ProcessImage} {boot : Boot} {f : File} {launch : Launch}

theorem rsp_below (l : x.Valid boot f launch) : x.rsp < x.stackTop := by
  have ⟨layout, laid⟩ := l.argBlock
  have some : 0 < (Stack.argBlock layout.stringsAddr launch.args launch.env x.auxv).length := by
    simp [Stack.argBlock, Bits.toBytes]
    omega
  have byte := laid.holdsArgBlock.2 0 some
  rw [Nat.add_zero, show Bits.ofNat 64 (x.regs.gpr.get .rsp).toNat = x.regs.gpr.get .rsp from
    BitVec.eq_of_toNat_eq (by simp [Bits.ofNat]), List.getElem?_eq_getElem some] at byte
  by_cases h : x.rsp < x.stackTop
  · exact h
  · have no : (Bits.toNat (x.regs.gpr.get .rsp) <ᵇ x.stackTop) = false :=
      Bool.eq_false_iff.2 fun yes => h (ltb_iff.1 yes)
    simp [no] at byte

theorem slot_mapped (l : x.Valid boot f launch) (room : 8 ≤ launch.stackBytes) {a : Nat}
    (low : x.rsp - 8 ≤ a) (high : a < x.rsp) :
    x.MappedAs a (writable := true) x.program.elf.executableStack := by
  have below := rsp_below l
  have above := l.stackAbove
  have size := l.stackSize
  unfold Launch.stackBytes at room
  unfold pageBytes at *
  refine l.stack a ?_ (by omega)
  unfold pageBytes
  omega

theorem slot_unmapped (l : x.Valid boot f launch) (tight : x.rsp = x.stackLow * pageBytes) {a : Nat}
    (low : x.rsp - 8 ≤ a) (high : a < x.rsp) : x.pages.get (a / pageBytes) = none := by
  have size := l.stackSize
  have guard : 0 < boot.guard := by
    have valid := l.settings
    simp only [Settings.valid, Bool.and_eq_true] at valid
    exact ltb_iff.1 valid.1.1.1.2
  cases e : x.pages.get (a / pageBytes) with
  | none => rfl
  | some m =>
    have room := l.stackRoom (a / pageBytes) (by rw [e]; rfl)
    unfold pageBytes at *
    omega

end Agree
