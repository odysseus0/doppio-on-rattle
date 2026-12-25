module

public import Agree.DecodeTranslate
public import Doppio.Bytes.Section
public meta import Lean.Elab.Tactic

/-!
# One instruction read by both decoders

`agrees cpu apx b` says that the bytes `b` are exactly one instruction for `Doppio.Bytes.decode`, and
that Rattle's `decodeBytes` reads its translation from them. The kernel evaluates it with a processor
of which only the vendor and one feature are known.
-/

@[expose] public section
namespace Agree.Decode
open X86

/-- Any processor of this vendor that has CMOV. -/
@[reducible] def withCmov (v : Vendor) (c : CpuModel) : CpuModel :=
  { c with vendor := v, features := fun f => f == .cmov || c.features f }

/-! ## A one-byte displacement as Rattle's decoder computes it

Lean's kernel multiplies numbers fast only in terms without variables, and the scale of a one-byte
displacement is read from a state that also holds the unknown processor. So that the kernel need not
multiply, the displacement is written as the same product on the other side. -/

/-- The same displacement, as a product if it fits in one byte. -/
def spelled (v : Bits 64) : Bits 64 :=
  let p := Bits.sext 64 (Bits.ofBytes 8 [v.setWidth 8]) * Bits.ofNat 64 1
  match h : Nat.beq p.toNat v.toNat with
  | true => p
  | false => v

theorem spelled_eq (v : Bits 64) : spelled v = v := by
  unfold spelled
  dsimp only
  split
  · rename_i h; exact BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)
  · rfl

/-- The `k` low bytes of a number. -/
def lowBytes : Nat → Nat → List Byte
  | 0, _ => []
  | k + 1, v => BitVec.ofNat 8 v :: lowBytes k (v / 256)

/-- How the bytes of an immediate become an operand. -/
inductive ImmForm
  /-- One byte, extended by its sign to the size of the operation. -/
  | short
  /-- At most four bytes, extended by their sign. -/
  | full
  /-- As many bytes as the operation has. -/
  | whole

/-- The form that the opcode selects. -/
def immForm : List Nat → ImmForm
  | b :: rest => match b == 0x66 || b / 16 == 4 with
    | true => immForm rest
    | false => match b == 0x83 || b == 0x6B || b == 0x6A with
      | true => .short
      | false => match b / 8 == 0x17 with
        | true => .whole
        | false => .full
  | [] => .full

/-- An immediate, computed from its bytes as Rattle's decoder does it. -/
def computedImm (k : ImmForm) (z : Size) (v : Nat) : Bits z.bits :=
  match k, z with
  | .short, z => Bits.zext z.bits (Bits.sext 64 (Bits.ofBytes 8 (lowBytes 1 v)))
  | .full, .b8 => Bits.zext 8 (Bits.sext 64 (Bits.ofBytes 8 (lowBytes 1 v)))
  | .full, .b16 => Bits.zext 16 (Bits.sext 64 (Bits.ofBytes 16 (lowBytes 2 v)))
  | .full, .b32 => Bits.zext 32 (Bits.sext 64 (Bits.ofBytes 32 (lowBytes 4 v)))
  | .full, .b64 => Bits.zext 64 (Bits.sext 64 (Bits.ofBytes 32 (lowBytes 4 v)))
  | .whole, z => Bits.zext z.bits (Bits.ofBytes 64 (lowBytes (z.bits / 8) v))

def spelledImm (k : ImmForm) (z : Size) (v : Bits z.bits) : Bits z.bits :=
  match h : Nat.beq (computedImm k z v.toNat).toNat v.toNat with
  | true => computedImm k z v.toNat
  | false => v

theorem spelledImm_eq (k : ImmForm) (z : Size) (v : Bits z.bits) : spelledImm k z v = v := by
  unfold spelledImm
  split
  · rename_i h; exact BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)
  · rfl

section
open X86.Insn

def respellAddress (a : Address) : Address := { a with disp := spelled a.disp }

def respellRegMem {z : Size} : RegMem z → RegMem z
  | .reg r => .reg r
  | .mem a => .mem (respellAddress a)

def respellSource (form : ImmForm) {z : Size} : RegMemImm z → RegMemImm z
  | .reg r => .reg r
  | .mem a => .mem (respellAddress a)
  | .imm v => .imm (spelledImm form z v)

def respellImm (form : ImmForm) {z : Size} : RegImm z → RegImm z
  | .reg r => .reg r
  | .imm v => .imm (spelledImm form z v)

def respellTwo (form : ImmForm) {z : Size} : TwoOperands z → TwoOperands z
  | .reg d o => .reg d (respellSource form o)
  | .mem a o => .mem (respellAddress a) (respellImm form o)

def respellRmw (form : ImmForm) {z : Size} : RmwOperands z → RmwOperands z
  | .reg d o => .reg d (respellSource form o)
  | .mem l a o => .mem l (respellAddress a) (respellImm form o)

def respellDest {z : Size} : RmwDest z → RmwDest z
  | .reg r => .reg r
  | .mem l a => .mem l (respellAddress a)

/-- The same instruction, with `spelled` displacements. -/
def respell (form : ImmForm) : Instr → Instr
  | .move (.mov z t) => .move (.mov z (respellTwo form t))
  | .move (.extend s z g z' o) => .move (.extend s z g z' (respellRegMem o))
  | .move (.lea z g a) => .move (.lea z g (respellAddress a))
  | .move (.cmovcc c z d o) => .move (.cmovcc c z d (respellRegMem o))
  | .exchange (.xchg z o g) => .exchange (.xchg z (respellRegMem o) g)
  | .stack (.push z o) => .stack (.push z (respellSource form o))
  | .stack (.pop z o) => .stack (.pop z (respellRegMem o))
  | .arithmetic (.alu op z (.inPlace t) e) => .arithmetic (.alu op z (.inPlace (respellRmw form t)) e)
  | .arithmetic (.withCarry op z (.inPlace t)) =>
    .arithmetic (.withCarry op z (.inPlace (respellRmw form t)))
  | .arithmetic (.unary op z (.inPlace d) e) =>
    .arithmetic (.unary op z (.inPlace (respellDest d)) e)
  | .arithmetic (.not z (.inPlace d)) => .arithmetic (.not z (.inPlace (respellDest d)))
  | .arithmetic (.cmp z t) => .arithmetic (.cmp z (respellTwo form t))
  | .arithmetic (.test z o i) => .arithmetic (.test z (respellRegMem o) (respellImm form i))
  | .arithmetic (.mul s z o e) => .arithmetic (.mul s z (respellRegMem o) e)
  | .arithmetic (.imul z d o e) => .arithmetic (.imul z d (respellRegMem o) e)
  | .arithmetic (.imulImm z g o v e) => .arithmetic (.imulImm z g (respellRegMem o) (spelledImm form z.size v) e)
  | .arithmetic (.div s z o e) => .arithmetic (.div s z (respellRegMem o) e)
  | .shift (.shift op z (.inPlace o) k e) => .shift (.shift op z (.inPlace (respellRegMem o)) k e)
  | .bitOps (.scan h z g o) => .bitOps (.scan h z g (respellRegMem o))
  | .bitOps (.setcc c o) => .bitOps (.setcc c (respellRegMem o))
  | .cache (.prefetch h a) => .cache (.prefetch h (respellAddress a))
  | i => i

theorem respellAddress_eq (a : Address) : respellAddress a = a := by
  unfold respellAddress; rw [spelled_eq]

theorem respellRegMem_eq {z : Size} (o : RegMem z) : respellRegMem o = o := by
  cases o <;> simp only [respellRegMem, respellAddress_eq]
theorem respellSource_eq {z : Size} (k) (o : RegMemImm z) : respellSource k o = o := by
  cases o <;> simp only [respellSource, respellAddress_eq, spelledImm_eq]
theorem respellImm_eq {z : Size} (k) (o : RegImm z) : respellImm k o = o := by
  cases o <;> simp only [respellImm, spelledImm_eq]
theorem respellTwo_eq {z : Size} (k) (o : TwoOperands z) : respellTwo k o = o := by
  cases o <;> simp only [respellTwo, respellAddress_eq, respellSource_eq, respellImm_eq]
theorem respellRmw_eq {z : Size} (k) (o : RmwOperands z) : respellRmw k o = o := by
  cases o <;> simp only [respellRmw, respellAddress_eq, respellSource_eq, respellImm_eq]
theorem respellDest_eq {z : Size} (o : RmwDest z) : respellDest o = o := by
  cases o <;> simp only [respellDest, respellAddress_eq]

theorem respell_eq (k) (i : Instr) : respell k i = i := by
  unfold respell
  split <;> simp only [respellAddress_eq, respellRegMem_eq, respellSource_eq, respellTwo_eq,
    respellRmw_eq, respellDest_eq, respellImm_eq, spelledImm_eq]

end

/-! ## The check -/

/-- What Doppio's decoder reads from exactly these bytes, in Rattle's syntax. -/
def expected (b : List Nat) : Option Instr :=
  match Doppio.Bytes.decode b with
  | some (d, n) => match Nat.beq n b.length with
    | true => translate d
    | false => none
  | none => none

/-- What Rattle's decoder reads from exactly these bytes. -/
def rattle (cpu : CpuModel) (apx : Bool) (b : List Nat) : Option Instr :=
  decodeBytes ⟨cpu, .long64, apx, false⟩ (b.map (BitVec.ofNat 8))

/-- **Both decoders read the same instruction from exactly the bytes `b`**, on every processor that
has CMOV and with APX switched on or off. -/
def Agrees (b : List Nat) : Prop :=
  ∃ d i, Doppio.Bytes.decode b = some (d, b.length) ∧ translate d = some i ∧
    ∀ (cpu : CpuModel) (apx : Bool), cpu.has .cmov = true →
      decodeBytes ⟨cpu, .long64, apx, false⟩ (b.map (BitVec.ofNat 8)) = some i

/-- What the kernel evaluates for the bytes `b`. -/
def Reads (cpu : CpuModel) (apx : Bool) (b : List Nat) : Prop :=
  match expected b with
  | some i => rattle cpu apx b = some (respell (immForm b) i)
  | none => False

/-- A string of `n` bytes as one number: the bytes, the first the lowest, and `n` above them. -/
def unkey (k : Nat) : List Nat := Doppio.Bytes.leBytes (k / 2 ^ 120) k

def Each (cpu : CpuModel) (apx : Bool) : List Nat → Prop
  | [] => True
  | k :: ks => Reads cpu apx (unkey k) ∧ Each cpu apx ks

theorem withCmov_eq {c : CpuModel} (h : c.has .cmov = true) : withCmov c.vendor c = c := by
  obtain ⟨v, a, b, l, f, x⟩ := c
  unfold withCmov
  congr 1
  funext g
  by_cases e : g = .cmov
  · subst e; simp only [beq_self_eq_true, Bool.true_or]; exact h.symm
  · simp only [beq_eq_false_iff_ne.mpr e, Bool.false_or]

theorem Reads.agrees {b : List Nat} (h : ∀ v c apx, Reads (withCmov v c) apx b) : Agrees b := by
  unfold Reads at h
  split at h
  · rename_i i e
    unfold expected at e
    split at e
    · rename_i d n e'
      split at e
      · rename_i l
        obtain rfl := Nat.eq_of_beq_eq_true l
        refine ⟨d, i, e', e, fun cpu apx has => ?_⟩
        have := h cpu.vendor cpu apx
        rw [withCmov_eq has, respell_eq] at this
        exact this
      · cases e
    · cases e
  · exact (h .intel ⟨.intel, fun _ _ => ⟨0, 0, 0, 0⟩, fun _ _ _ => 0, fun _ => true, fun _ => true,
      .absent⟩ false).elim

theorem Each.agrees {l : List Nat} (h : ∀ v c apx, Each (withCmov v c) apx l) :
    ∀ k ∈ l, Agrees (unkey k) := by
  induction l with
  | nil => exact fun _ m => nomatch m
  | cons k ks ih =>
    intro k' m
    cases m with
    | head => exact Reads.agrees fun v c apx => (h v c apx).1
    | tail _ m => exact ih (fun v c apx => (h v c apx).2) k' m

theorem Each.of {l : List Nat}
    (h : ∀ c apx, Each (withCmov .intel c) apx l ∧ Each (withCmov .amd c) apx l) :
    ∀ k ∈ l, Agrees (unkey k) :=
  Each.agrees fun v c apx => match v with
    | .intel => (h c apx).1
    | .amd => (h c apx).2

/-- Proves `Each cpu apx l` for a list literal: every step is left to the kernel. -/
elab "kernel_each" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => do
  let t ← Lean.instantiateMVars (← g.getType)
  let #[cpu, apx, l] := t.getAppArgs | throwError "not a list of instructions"
  let mut items := #[]
  let mut l := l
  repeat
    let l' ← Lean.Meta.whnfD l
    let_expr List.cons _ b bs := l' | break
    items := items.push b
    l := bs
  let instr := Lean.mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``X86.Instr)
  let step (k : Lean.Expr) (rest : Lean.Expr × Lean.Expr) : Lean.Expr × Lean.Expr :=
    let b := Lean.mkApp (Lean.mkConst ``unkey) k
    let one := Lean.mkApp3 (Lean.mkConst ``Reads) cpu apx b
    let proof := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) instr
      (Lean.mkApp3 (Lean.mkConst ``rattle) cpu apx b)
    (Lean.mkApp2 (Lean.mkConst ``And) one rest.1, Lean.mkApp4 (Lean.mkConst ``And.intro) one rest.1
      proof rest.2)
  let r := items.foldr step (Lean.mkConst ``True, Lean.mkConst ``True.intro)
  g.assign r.2
  return []

end Agree.Decode
