module

public import Doppio.Safe.Step

/-!
# An instruction does the same at two addresses

Kraken's meaning of an instruction depends on its place only through the numbers that its constants stand for. So an
instruction whose constants stand for the same numbers at two places does the same at both, and goes on at the two
places' next addresses.
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label!)
open Kraken.X64
open ConLecheX86.Start.Safe (AllS)

/-! ## Constants that stand for the same number -/

section
variable (L₁ L₂ : Labels) (p₁ p₂ : Std.Rco Int64)

def SameConst (c : ConstExpr) : Prop := @ConstExpr.interp! L₁ c p₁ = @ConstExpr.interp! L₂ c p₂

def SameAddr (a : AddrExpr) : Prop :=
  ∀ (z : AddressSize) (s : Reg64s), @AddrExpr.interp L₁ z a s p₁ = @AddrExpr.interp L₂ z a s p₂

def SameRM {w : Width} : RegOrMem w → Prop
  | .reg _ => True
  | .mem a => SameAddr L₁ L₂ p₁ p₂ a

def SameOperand {w : Width} : Operand w → Prop
  | .regOrMem m => SameRM L₁ L₂ p₁ p₂ m
  | .imm c => SameConst L₁ L₂ p₁ p₂ c

def SameCount : ShiftCountExpr → Prop
  | .cl => True
  | .imm8 c => SameConst L₁ L₂ p₁ p₂ c

/-- An operation of Doppio's table that goes on at the next instruction, with constants that stand for the same
numbers at both places. -/
def SameOp {w : Width} : Operation w → Prop
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s | .or d s | .xor d s =>
    SameRM L₁ L₂ p₁ p₂ d ∧ SameOperand L₁ L₂ p₁ p₂ s
  | .movzx d s | .movsx d s => SameRM L₁ L₂ p₁ p₂ d ∧ SameRM L₁ L₂ p₁ p₂ s
  | .push s => SameOperand L₁ L₂ p₁ p₂ s
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d => SameRM L₁ L₂ p₁ p₂ d
  | .cmovcc _ _ s | .mul s | .div s | .bsr _ s => SameRM L₁ L₂ p₁ p₂ s
  | .lea _ a | .prefetch _ a => SameAddr L₁ L₂ p₁ p₂ a
  | .imul d s t => (∀ d' ∈ d, SameRM L₁ L₂ p₁ p₂ d') ∧ SameRM L₁ L₂ p₁ p₂ s ∧ SameOperand L₁ L₂ p₁ p₂ t
  | .shl d c | .shr d c | .sar d c => SameRM L₁ L₂ p₁ p₂ d ∧ SameCount L₁ L₂ p₁ p₂ c
  | .bswap _ => True
  | .xchg d _ => SameRM L₁ L₂ p₁ p₂ d
  | _ => False

end

section
variable {L₁ L₂ : Labels} {p₁ p₂ : Std.Rco Int64} {w : Width}

theorem SameRM.interp {o : RegOrMem w} (h : SameRM L₁ L₂ p₁ p₂ o) (z : AddressSize) (s : MachineData)
    (k : w.type → MachineData → Effects) :
    @RegOrMem.interp w L₁ z o s p₁ k = @RegOrMem.interp w L₂ z o s p₂ k := by
  cases o with
  | reg _ => rfl
  | mem a => simp only [RegOrMem.interp, h z]

theorem SameRM.set {o : RegOrMem w} (h : SameRM L₁ L₂ p₁ p₂ o) (z : AddressSize) (s : MachineData)
    (v : w.type) (k : MachineData → Effects) :
    @MachineData.set w L₁ z s o v p₁ k = @MachineData.set w L₂ z s o v p₂ k := by
  cases o with
  | reg _ => rfl
  | mem a => simp only [MachineData.set, h z]

theorem SameOperand.interp {o : Operand w} (h : SameOperand L₁ L₂ p₁ p₂ o) (z : AddressSize) (s : MachineData)
    (k : w.type → MachineData → Effects) :
    @Operand.interp w L₁ z o s p₁ k = @Operand.interp w L₂ z o s p₂ k := by
  cases o with
  | regOrMem m => exact SameRM.interp h z s k
  | imm c => simp only [Operand.interp, show @ConstExpr.interp! L₁ c p₁ = @ConstExpr.interp! L₂ c p₂ from h]

theorem SameCount.interp {c : ShiftCountExpr} (h : SameCount L₁ L₂ p₁ p₂ c) (s : MachineData) :
    @ShiftCountExpr.interp L₁ c s p₁ = @ShiftCountExpr.interp L₂ c s p₂ := by
  cases c with
  | cl => rfl
  | imm8 c => simp only [ShiftCountExpr.interp, show @ConstExpr.interp! L₁ c p₁ = @ConstExpr.interp! L₂ c p₂ from h]

/-- **Such an operation does the same at both places**, whatever comes after it. -/
theorem SameOp.interp {op : Operation w} (h : SameOp L₁ L₂ p₁ p₂ op) (z : AddressSize) (s : MachineData)
    (next : MachineData → Effects) (jmp jmp' : Int64 → MachineData → Effects) :
    @Operation.interp L₁ z w op p₁ s next jmp = @Operation.interp L₂ z w op p₂ s next jmp' := by
  cases op <;> try exact h.elim
  case imul d s1 s2 =>
    obtain ⟨hd, h1, h2⟩ := h
    simp only [Operation.interp, h1.interp, h2.interp]
    cases d with
    | none => simp only [h1.set]
    | some d => simp only [(hd d rfl).set]
  case xchg d r =>
    cases d with
    | reg _ => rfl
    | mem a => simp only [Operation.interp, show @AddrExpr.interp L₁ z a _ p₁ = @AddrExpr.interp L₂ z a _ p₂ from h z _]
  case lea d a => simp only [Operation.interp,
    show ∀ r, @AddrExpr.interp L₁ z a r p₁ = @AddrExpr.interp L₂ z a r p₂ from h z]
  case bswap r => rfl
  case prefetch => rfl
  case push s => simp only [Operation.interp, SameOperand.interp h]
  case shl d c | shr d c | sar d c =>
    simp only [Operation.interp, h.1.interp, h.1.set, ShiftCountExpr.interpMasked, h.2.interp]
    rfl
  all_goals first
    | (simp only [Operation.interp, SameRM.interp h, SameRM.set h]; done)
    | (simp only [Operation.interp, SameRM.set h]; done)
    | (simp only [Operation.interp, SameRM.interp h]; done)
    | (simp only [Operation.interp, h.1.interp, h.2.interp, h.1.set]; done)
    | (simp only [Operation.interp, h.1.interp, h.2.interp]; done)
    | (simp only [Operation.interp, h.2.interp, h.1.set]; done)

end

/-! ## The next address -/

section
variable {Rd Wr : Nat → Prop} {P Q : MachineState → Prop}

/-- What `e` ends in satisfies `P` as soon as what `e'` ends in satisfies `Q`. -/
def Gives (Rd Wr : Nat → Prop) (Q P : MachineState → Prop) (e' e : Effects) : Prop :=
  AllS Rd Wr Q e' → AllS Rd Wr P e

theorem gives_undefined {α : Type} [Kraken.NondetSupportingType α] {k k' : α → Effects}
    (h : ∀ v, Gives Rd Wr Q P (k' v) (k v)) : Gives Rd Wr Q P (.undefined k') (.undefined k) :=
  fun t v => h v (t v)

theorem gives_read {a : BitVec 64} {n : UInt64} {k k' : Unit → Effects} (h : Gives Rd Wr Q P (k' ()) (k ())) :
    Gives Rd Wr Q P (Kraken.require_access require_read_access a n k')
      (Kraken.require_access require_read_access a n k) := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact fun t => ⟨t.1, h t.2⟩
  · exact fun t => ⟨t.1, t.2.1, h t.2.2⟩

theorem gives_write {a : BitVec 64} {n : UInt64} {k k' : Unit → Effects} (h : Gives Rd Wr Q P (k' ()) (k ())) :
    Gives Rd Wr Q P (Kraken.require_access require_write_access a n k')
      (Kraken.require_access require_write_access a n k) := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact fun t => ⟨t.1, h t.2⟩
  · exact fun t => ⟨t.1, t.2.1, h t.2.2⟩

theorem gives_load {s : MachineData} {a : BitVec 64} {w : Width} {k k' : w.type → MachineData → Effects}
    (h : ∀ v s, Gives Rd Wr Q P (k' v s) (k v s)) : Gives Rd Wr Q P (s.load a w k') (s.load a w k) := by
  refine gives_read ?_
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact id
  | some i => exact h _ _

theorem gives_store {s : MachineData} {a : BitVec 64} {w : Width} {v : w.type} {k k' : MachineData → Effects}
    (h : ∀ s, Gives Rd Wr Q P (k' s) (k s)) : Gives Rd Wr Q P (s.store a v k') (s.store a v k) := by
  refine gives_write ?_
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact id
  | some i => exact h _

theorem gives_rmw {s : MachineData} {a : BitVec 64} {w : Width} {op : w.type → Option w.type}
    {k k' : w.type → MachineData → Effects} (h : ∀ v s, Gives Rd Wr Q P (k' v s) (k v s)) :
    Gives Rd Wr Q P (s.rmw a w op k') (s.rmw a w op k) := by
  refine gives_read (gives_write ?_)
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact id
  | some i =>
    dsimp only
    cases op (.ofInt _ i) with
    | none => exact h _ _
    | some _ => exact h _ _

variable [Labels] [AddressSize] {p : Std.Rco Int64}

theorem gives_rm {w : Width} {o : RegOrMem w} {s : MachineData} {k k' : w.type → MachineData → Effects}
    (h : ∀ v s, Gives Rd Wr Q P (k' v s) (k v s)) : Gives Rd Wr Q P (o.interp s p k') (o.interp s p k) := by
  cases o with
  | reg r => exact h _ _
  | mem a => exact gives_load h

theorem gives_operand {w : Width} {o : Operand w} {s : MachineData} {k k' : w.type → MachineData → Effects}
    (h : ∀ v s, Gives Rd Wr Q P (k' v s) (k v s)) : Gives Rd Wr Q P (o.interp s p k') (o.interp s p k) := by
  cases o with
  | regOrMem m => exact gives_rm h
  | imm v => exact h _ _

theorem gives_set {w : Width} {d : Dst w} {s : MachineData} {v : w.type} {k k' : MachineData → Effects}
    (h : ∀ s, Gives Rd Wr Q P (k' s) (k s)) : Gives Rd Wr Q P (s.set d v p k') (s.set d v p k) := by
  cases d with
  | reg r => exact h _
  | mem a => exact gives_store h

omit [Labels] [AddressSize] in
theorem gives_ite {c : Prop} [Decidable c] {a b a' b' : Effects} (ha : Gives Rd Wr Q P a' a)
    (hb : Gives Rd Wr Q P b' b) : Gives Rd Wr Q P (if c then a' else b') (if c then a else b) := by
  split <;> assumption

/-- The operations that go on at the next instruction. -/
def goesOn {w : Width} : Operation w → Bool
  | .mov .. | .movzx .. | .movsx .. | .push .. | .pop .. | .setcc .. | .cmovcc .. | .lea .. | .add .. | .adc ..
  | .sub .. | .sbb .. | .cmp .. | .test .. | .and .. | .or .. | .xor .. | .inc .. | .dec .. | .neg .. | .not ..
  | .mul .. | .div .. | .imul .. | .shl .. | .shr .. | .sar .. | .bswap .. | .bsr .. | .xchg .. | .prefetch .. => true
  | _ => false

/-- **An operation that goes on at the next instruction hands on what holds there.** -/
theorem gives_op {w : Width} (op : Operation w) (hp : goesOn op = true) (s : MachineData)
    {next next' : MachineData → Effects} {jmp jmp' : Int64 → MachineData → Effects}
    (h : ∀ s, Gives Rd Wr Q P (next' s) (next s)) :
    Gives Rd Wr Q P (op.interp p s next' jmp') (op.interp p s next jmp) := by
  cases op <;> first | (exact Bool.noConfusion hp) | skip
  case xchg d r => cases d with
    | reg _ => exact h _
    | mem _ => simp only [Operation.interp]; exact gives_rmw fun _ _ => h _
  case bswap r => cases w <;> first | exact h _ | exact gives_undefined fun _ => h _
  all_goals
    simp only [Operation.interp]
    repeat' first
      | exact h _
      | exact fun t => t.elim
      | refine gives_load fun _ _ => ?_
      | refine gives_store fun _ => ?_
      | refine gives_operand fun _ _ => ?_
      | refine gives_rm fun _ _ => ?_
      | refine gives_set fun _ => ?_
      | refine gives_undefined fun _ => ?_
      | refine gives_ite ?_ ?_

end

theorem goesOn_of_same {L₁ L₂ : Labels} {p₁ p₂ : Std.Rco Int64} {w : Width} {op : Operation w}
    (h : SameOp L₁ L₂ p₁ p₂ op) : goesOn op = true := by
  cases op <;> first | rfl | exact h.elim

end Agree.Along
