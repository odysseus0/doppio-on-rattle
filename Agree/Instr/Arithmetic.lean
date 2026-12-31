module

public import Agree.Instr.Covers

/-!
# Comparison, carries, and arithmetic on one operand

`cmp`, `test`, `adc`, `sbb`, `inc`, `dec`, `neg` and `not`: for each, Kraken's model allows whatever Rattle's does.
The two models write the same result, so what is left to show each time is that the flags are equal
(`Agree/Model/Flags.lean`). `Held.finish` is the common last step, where an instruction writes its flags.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop}

/-- The flags are the last thing that an instruction writes. -/
theorem Held.finish (h : Held s W p r₀ x₀ k r x) {write : Sem Unit} {T : StatusFlags → Prop}
    (writes : Writes s r.flags write T) (a : ∀ t, T t → post ⟨{ k with status := t }, p.upper⟩) :
    s.Runs write r x fun _ r' y => Ends s W post r₀ x₀ r' y := by
  refine writes r x _ rfl fun t possible => ?_
  refine (h.setFlags (status := t) ?_).ends (a t possible)
  rw [show r.flags = _ from h.rel.flags]
  rfl

section
variable [Labels]

/-! ## Comparison -/

theorem covers_cmp {d : RegOrMem w} {o : Operand w} {t : TwoOperands (size w)}
    (e : twoOperands p d o = some t) (ok : Fine d) (ok' : FineSource o) :
    Covers p (.cmp d o) (.arithmetic (.cmp (size w) t)) := by
  intro s late W post k r x h _ a
  refine .bind (.done rfl ?_)
  refine .bind ?_
  rw [twoOperands_left e]
  have a : Allows W post (d.interp k p fun u k => o.interp k p fun v k =>
    .done ⟨{ k with status := statusSub u v }, p.upper⟩) := a
  refine h.read ok a fun u y h a => .bind ?_
  refine h.right e ok' a fun v y h a => ?_
  refine h.finish (write := (FlagChange.exact (compareFlags (word u) (word v))).write)
    (writes_exact ?_) (T := (· = _)) fun t possible => possible ▸ a
  refine .trans ?_ (flags_sub (wide w) u v _)
  cases w <;> rfl

/-- The second operand of `test` is not in memory. -/
def regImm (p : Std.Rco Int64) : Operand w → Option (RegImm (size w))
  | .regOrMem (.reg g) => some (.reg (reg g))
  | .regOrMem (.mem _) => none
  | .imm v => some (.imm (word (constant p w v)))

theorem At.regImm (h : At s late W p r₀ x₀ k r x) {o : Operand w} {i : RegImm (size w)}
    (e : regImm p o = some i) {ret : w.type → MachineData → Effects}
    (a : Allows W post (o.interp k p ret)) {Q : Bits (size w).bits → Regs → InstrState → Prop}
    (K : ∀ v, Allows W post (ret v k) → Q (word v) r x) : s.Runs i.read r x Q := by
  unfold Agree.regImm at e
  split at e <;> cases e
  · exact h.readReg _ (K _ a)
  · exact .done rfl (K _ a)

theorem covers_test {d : RegOrMem w} {o : Operand w} {i : RegImm (size w)}
    (e : regImm p o = some i) (ok : Fine d) :
    Covers p (.test d o) (.arithmetic (.test (size w) (regMem p d) i)) := by
  intro s late W post k r x h _ a
  refine .bind (.done rfl ?_)
  have a : Allows W post (d.interp k p fun u k => o.interp k p fun v k => .undefined fun af =>
    .done ⟨{ k with status := .from_result (u &&& v) { cf := false, af, of := false } },
      p.upper⟩) := a
  refine .bind (h.read ok a fun u y h a => .bind ?_)
  refine h.regImm e a fun v a => ?_
  rw [show word u &&& word v = word (u &&& v) from word_map (f := (· &&& ·))]
  exact h.finish logic_writes fun t ⟨af, e⟩ => e ▸ a af

/-! ## Carries -/

def carryOp : CarryOp → RegOrMem w → Operand w → Operation w
  | .adc => .adc | .sbb => .sbb

/-- The result in Kraken's model. -/
def carryResult {n : Nat} : CarryOp → (v b : BitVec n) → Bool → BitVec n
  | .adc, v, b, c => b + v + BitVec.ofNat n c.toNat
  | .sbb, v, b, c => v - b - BitVec.ofNat n c.toNat

/-- The flags in Kraken's model. -/
def carryStatus {n : Nat} : CarryOp → (v b : BitVec n) → Bool → StatusFlags
  | .adc, v, b, c => statusAdc b v c
  | .sbb, v, b, c => statusSbb v b c

theorem apply_carry {op : CarryOp} {c : Bool} {v b : w.type} :
    op.apply c (word v) (word b) = word (carryResult op v b c) := by
  have e : op.apply (n := w.bits) c v b = carryResult op v b c := by
    cases op with
    | adc => rw [carryResult, ← ofBool_eq, BitVec.add_comm b v]; rfl
    | sbb => rw [carryResult, ← ofBool_eq]; rfl
  rw [← e]
  cases w <;> rfl

theorem flags_carry {op : CarryOp} {c : Bool} {v b : w.type} {old : Flags} :
    op.flags (word v) (word b) (op.apply c (word v) (word b)) old = flagsOf (carryStatus op v b c) old.df := by
  cases op with
  | adc => refine .trans ?_ (flags_adc (wide w) b v c _); cases w <;> rfl
  | sbb => refine .trans ?_ (flags_sbb (wide w) v b c _); cases w <;> rfl

theorem covers_carry {op : CarryOp} {d : RegOrMem w} {o : Operand w} {t : RmwOperands (size w)}
    (e : updates p d o = some t) (ok : Fine d) (ok' : FineSource o) :
    Covers p (carryOp op d o) (.arithmetic (.withCarry op (size w) (.inPlace t))) := by
  intro s late W post k r x h _ a
  obtain ⟨u, e, source, dest⟩ := updates_some e
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  rw [source, dest, show r.flags.cf = k.status.cf by rw [show r.flags = _ from h.rel.flags]; rfl]
  have a : Allows W post (o.interp k p fun b k => d.interp k p fun v k =>
    MachineData.set { k with status := carryStatus op v b k.status.cf } d (carryResult op v b k.status.cf) p
      fun data => .done ⟨data, p.upper⟩) := by cases op <;> exact a
  refine h.right e ok' a fun b y h a => ?_
  exact .bind (h.modify ok a (g := fun v => carryResult op v b k.status.cf)
    (T := fun v t => t = carryStatus op v b k.status.cf) (next := fun data => .done ⟨data, p.upper⟩)
    (fun v => apply_carry) (fun v => ⟨_, rfl⟩) (fun v a t possible => possible ▸ a)
    fun v k' r' z h' status df rest => h'.finish
      (writes_exact (set := op.flags (word v) (word b) (op.apply k.status.cf (word v) (word b))) flags_carry) rest)

/-! ## One operand -/

def unaryOp : UnaryOp → RegOrMem w → Operation w
  | .inc => .inc | .dec => .dec | .neg => .neg

/-- The flags in Kraken's model. `c` is the carry flag before, which `inc` and `dec` keep. -/
def unaryStatus {n : Nat} : UnaryOp → (v : BitVec n) → (c : Bool) → StatusFlags
  | .inc, v, c => statusInc v c
  | .dec, v, c => statusDec v c
  | .neg, v, _ => statusNeg v

theorem word_unary {op : UnaryOp} {a : w.type} :
    op.apply (word a) = word (op.apply (n := w.bits) a) := by cases w <;> rfl

theorem flags_unary {op : UnaryOp} {v : w.type} {c : Bool} {old : Flags} (carry : old.cf = c) :
    op.flags (word v) (word (op.apply (n := w.bits) v)) old = flagsOf (unaryStatus op v c) old.df := by
  cases op with
  | inc => refine .trans ?_ (flags_statusInc (wide w) v carry); cases w <;> rfl
  | dec => refine .trans ?_ (flags_statusDec (wide w) v carry); cases w <;> rfl
  | neg => refine .trans ?_ (flags_neg (wide w) v _); cases w <;> rfl

theorem covers_unary {op : UnaryOp} {d : RegOrMem w} (ok : Fine d) :
    Covers p (unaryOp op d)
      (.arithmetic (.unary op (size w) (.inPlace ((regMem p d).rmwDest .unlocked)) .set)) := by
  intro s late W post k r x h left a
  refine .bind (.done rfl ?_)
  have carry : r.flags.cf = k.status.cf := by rw [show r.flags = _ from h.rel.flags]; rfl
  show s.Runs (Ndd.modifyWithFlags (.inPlace ((regMem p d).rmwDest .unlocked)) (fun a => op.apply a)
    fun a x => FlagEffect.write (.exact (op.flags a x)) .set) r x _
  have a : Allows W post (d.interp k p fun v k =>
    MachineData.set { k with status := unaryStatus op v k.status.cf } d (op.apply (n := w.bits) v) p
      fun data => .done ⟨data, p.upper⟩) := by cases op <;> exact a
  refine h.update ok a (g := fun v => op.apply (n := w.bits) v) (T := fun v t => t = unaryStatus op v k.status.cf)
    (fun v => word_unary) (fun v => ⟨_, rfl⟩) (fun v a t possible => possible ▸ a)
    (fun v => writes_exact (set := op.flags (word v) (word (op.apply (n := w.bits) v))) (flags_unary carry)) ?_
  rintro m rfl v t rfl
  exact left _ (by cases op <;> first | exact ⟨rfl, carry.symm⟩ | exact rfl)

theorem covers_not {d : RegOrMem w} (ok : Fine d) :
    Covers p (.not d)
      (.arithmetic (.not (size w) (.inPlace ((regMem p d).rmwDest .unlocked)))) := by
  intro s late W post k r x h _ a
  refine .bind (.done rfl (.bind ?_))
  have a : Allows W post (d.interp k p fun v k => k.set d (~~~v) p fun data =>
    .done ⟨data, p.upper⟩) := a
  refine h.modify ok a (g := fun v => ~~~v) (T := fun _ t => t = k.status)
    (next := fun data => .done ⟨data, p.upper⟩)
    (fun v => by cases w <;> rfl) (fun v => ⟨_, rfl⟩) (fun v a t possible => by rw [possible]; exact a)
    fun v k' r' z h' status df rest => .done rfl ?_
  exact h'.ends (by have := rest _ rfl; rwa [← status] at this)

end
end Agree
