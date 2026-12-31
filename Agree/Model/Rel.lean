module

public import Agree.Model.Flags
public import Agree.Model.Pieces

/-!
# States of the two models that agree

`Rel` relates a state of Kraken's model to the integer registers and memory of a thread in Rattle's
model. Kraken's memory is a finite map from linear addresses; the process of Rattle's model reaches
storage through an address space.
-/

@[expose] public section
namespace Agree
open X86 X86.User
open Kraken.X64 (Reg64 Reg64s Width MachineData Effects StatusFlags)

/-! ## Names -/

def gpr : Reg64 → Gpr
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx
  | .rsi => .rsi | .rdi => .rdi | .rsp => .rsp | .rbp => .rbp
  | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

def size : Width → Size
  | .W8 => .b8 | .W16 => .b16 | .W32 => .b32 | .W64 => .b64

/-- The same bits. The two models write the width of an operand differently. -/
def word : {w : Width} → BitVec w.bits → Bits (size w).bits
  | .W8, v => v | .W16, v => v | .W32, v => v | .W64, v => v

def reg : {w : Width} → Kraken.X64.Reg w → Insn.Reg (size w)
  | _, .low r _ => .low (gpr r)
  | _, .ah => .high .ah | _, .bh => .high .bh | _, .ch => .high .ch | _, .dh => .high .dh

theorem gpr_injective : ∀ r r' : Reg64, gpr r = gpr r' → r = r' := by
  intro r r' h
  cases r <;> cases r' <;> first | rfl | cases h

/-! ## States -/

/-- A byte of Kraken's memory is readable in the process, holds the same value, and is changed by
nobody else. The process may also write the bytes in `W`. -/
structure MemRel (s : WpEnv) (W : BitVec 64 → Prop) (d : DataMem) (m : Contents) : Prop where
  low : ∀ la : BitVec 64, la ∈ d → la.toNat < 2 ^ 47
  read : ∀ (la : BitVec 64) (b : UInt8), d[la]? = some b → ∃ a, s.space.lookup .read la.toNat = some a ∧
    s.footprint.stable a ∧ m.get a = b.toBitVec
  write : ∀ la : BitVec 64, la ∈ d → W la → ∃ a, s.space.lookup .read la.toNat = some a ∧
    s.space.lookup .write la.toNat = some a ∧ s.footprint.writable a

structure Rel (s : WpEnv) (W : BitVec 64 → Prop) (k : MachineData) (a : IntRegs) (m : Contents) :
    Prop where
  gpr : ∀ r, a.gpr.get (gpr r) = k.regs.get64 r
  flags : a.flags = flagsOf k.status k.df
  mem : MemRel s W k.dmem m

/-! ## What Kraken's model says of an instruction -/

/-- Every outcome that the tree of effects leaves open satisfies `post`, and every byte that is
written is in `W`. `Kraken.Effects.All` is the same without the second part. -/
def Allows (W : BitVec 64 → Prop) (post : Kraken.MachineState MachineData → Prop) : Effects → Prop
  | .done a => post a
  | @Kraken.Effects.undefined _ α _ ret => ∀ v : α, Allows W post (ret v)
  | .require_read_access _ ok | .require_exec_access _ ok => Allows W post (ok ())
  | .require_write_access span ok =>
    (∀ x : BitVec 64, span.lower.val ≤ x.toNat → x.toNat < span.upper.val → W x) ∧ Allows W post (ok ())
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp .. | .nonmem_load ..
  | .nonmem_store .. | .nonmem_rmw .. => False

variable {W : BitVec 64 → Prop} {post : Kraken.MachineState MachineData → Prop}

theorem Allows.all {e : Effects} (h : Allows W post e) : e.All post := by
  induction e with
  | done => exact h
  | undefined _ ih => exact fun v => ih v (h v)
  | require_read_access _ _ ih | require_exec_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h.2
  | _ => exact h

/-- If any byte may be written, `Allows` says what Kraken's own definition does. -/
theorem allows_iff {e : Effects} : Allows (fun _ => True) post e ↔ e.All post := by
  refine ⟨Allows.all, fun h => ?_⟩
  induction e with
  | done => exact h
  | undefined _ ih => exact fun v => ih v (h v)
  | require_read_access _ _ ih | require_exec_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ⟨fun _ _ _ => trivial, ih () h⟩
  | _ => exact h

end Agree
