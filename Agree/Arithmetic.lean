module

public import Agree.Instructions

/-!
# Comparison, carries, and arithmetic on one operand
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

theorem word_carry {f : {n : Nat} → Bits n → Bits n → Bits n} {op : CarryOp} {c : Bool}
    {a b : w.type} : op.apply c (word a) (word b) = word (op.apply (n := w.bits) c a b) := by
  cases w <;> rfl

theorem covers_carry {op : CarryOp} {d : RegOrMem w} {o : Operand w} {t : RmwOperands (size w)}
    (e : updates p d o = some t) (ok : Fine d) (ok' : FineSource o) :
    Covers p (carryOp op d o) (.arithmetic (.withCarry op (size w) (.inPlace t))) := by
  intro s late W post k r x h _ a
  obtain ⟨u, e, source, dest⟩ := updates_some e
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  rw [source, dest]
  have same : r.flags = flagsOf k.status k.df := h.rel.flags
  have carry : r.flags.cf = k.status.cf := by rw [same]; rfl
  have old {k' : MachineData} {r' y} (h' : Held s W p r x k' r' y) (status : k'.status = k.status)
      (df : k'.df = k.df) : r'.flags = r.flags := by
    rw [show r'.flags = _ from h'.rel.flags, same, status, df]
  rw [carry]
  cases op with
  | adc =>
    refine h.right e ok' a fun b y h a => ?_
    refine .bind (h.modify ok a (g := fun v => CarryOp.adc.apply (n := w.bits) k.status.cf v b)
      (T := fun v t => t = statusAdc b v k.status.cf)
      (next := fun data => .done ⟨data, p.upper⟩)
      (fun v => word_carry (f := (· + ·))) (fun v => ⟨_, rfl⟩) (fun v a t possible => ?_)
      fun v k' r' z h' status df rest => ?_)
    rotate_left
    · refine h'.finish (writes_exact (set := fun f => CarryOp.adc.flags (word v) (word b)
        (CarryOp.adc.apply k.status.cf (word v) (word b)) f) (t := statusAdc b v k.status.cf) ?_) fun t possible => rest t possible
      refine .trans ?_ (flags_adc (wide w) b v k.status.cf _)
      cases w <;> rfl
    · subst possible
      have : CarryOp.adc.apply (n := w.bits) k.status.cf v b =
          b + v + BitVec.ofNat w.bits k.status.cf.toNat := by
        rw [← ofBool_eq, BitVec.add_comm b v]; rfl
      rw [this]
      exact a
  | sbb =>
    refine h.right e ok' a fun b y h a => ?_
    refine .bind (h.modify ok a (g := fun v => CarryOp.sbb.apply (n := w.bits) k.status.cf v b)
      (T := fun v t => t = statusSbb v b k.status.cf)
      (next := fun data => .done ⟨data, p.upper⟩)
      (fun v => word_carry (f := (· + ·))) (fun v => ⟨_, rfl⟩) (fun v a t possible => ?_)
      fun v k' r' z h' status df rest => ?_)
    rotate_left
    · refine h'.finish (writes_exact (set := fun f => CarryOp.sbb.flags (word v) (word b)
        (CarryOp.sbb.apply k.status.cf (word v) (word b)) f) (t := statusSbb v b k.status.cf) ?_) fun t possible => rest t possible
      refine .trans ?_ (flags_sbb (wide w) v b k.status.cf _)
      cases w <;> rfl
    · subst possible
      have : CarryOp.sbb.apply (n := w.bits) k.status.cf v b =
          v - b - BitVec.ofNat w.bits k.status.cf.toNat := by
        rw [← ofBool_eq]; rfl
      rw [this]
      exact a

/-! ## One operand -/

def unaryOp : UnaryOp → RegOrMem w → Operation w
  | .inc => .inc | .dec => .dec | .neg => .neg

theorem word_unary {op : UnaryOp} {a : w.type} :
    op.apply (word a) = word (op.apply (n := w.bits) a) := by cases w <;> rfl

theorem covers_unary {op : UnaryOp} {d : RegOrMem w} (ok : Fine d) :
    Covers p (unaryOp op d)
      (.arithmetic (.unary op (size w) (.inPlace ((regMem p d).rmwDest .unlocked)) .set)) := by
  intro s late W post k r x h left a
  refine .bind (.done rfl ?_)
  have carry : r.flags.cf = k.status.cf := by rw [show r.flags = _ from h.rel.flags]; rfl
  show s.Runs (Ndd.modifyWithFlags (.inPlace ((regMem p d).rmwDest .unlocked)) (fun a => op.apply a)
    fun a x => FlagEffect.write (.exact fun f => op.flags a x f) .set) r x _
  cases op with
  | inc =>
    have a : Allows W post (d.interp k p fun v k =>
      MachineData.set { k with status := statusInc v k.status.cf } d (v + 1#w.bits) p
        fun data => .done ⟨data, p.upper⟩) := a
    refine h.update ok a (g := fun v => v + 1#w.bits) (T := fun v t => t = statusInc v k.status.cf)
      (fun v => word_unary)
      (fun v => ⟨_, rfl⟩) (fun v a t possible => by rw [possible]; exact a)
      (fun v => writes_exact (set := fun f => UnaryOp.inc.flags (word v) (word (UnaryOp.inc.apply (n := w.bits) v)) f)
        (t := statusInc v k.status.cf) ?_) ?_
    · refine .trans ?_ (flags_statusInc (wide w) v carry)
      cases w <;> rfl
    · rintro m rfl v t rfl
      exact left _ ⟨rfl, carry.symm⟩
  | dec =>
    have a : Allows W post (d.interp k p fun v k =>
      MachineData.set { k with status := statusDec v k.status.cf } d (v - 1#w.bits) p
        fun data => .done ⟨data, p.upper⟩) := a
    refine h.update ok a (g := fun v => v - 1#w.bits) (T := fun v t => t = statusDec v k.status.cf)
      (fun v => word_unary)
      (fun v => ⟨_, rfl⟩) (fun v a t possible => by rw [possible]; exact a)
      (fun v => writes_exact (set := fun f => UnaryOp.dec.flags (word v) (word (UnaryOp.dec.apply (n := w.bits) v)) f)
        (t := statusDec v k.status.cf) ?_) ?_
    · refine .trans ?_ (flags_statusDec (wide w) v carry)
      cases w <;> rfl
    · rintro m rfl v t rfl
      exact left _ ⟨rfl, carry.symm⟩
  | neg =>
    have a : Allows W post (d.interp k p fun v k =>
      MachineData.set { k with status := statusNeg v } d (-v) p fun data => .done ⟨data, p.upper⟩) := a
    refine h.update ok a (g := fun v => -v) (T := fun v t => t = statusNeg v)
      (fun v => word_unary)
      (fun v => ⟨_, rfl⟩) (fun v a t possible => by rw [possible]; exact a)
      (fun v => writes_exact (set := fun f => UnaryOp.neg.flags (word v) (word (UnaryOp.neg.apply (n := w.bits) v)) f)
        (t := statusNeg v) ?_) ?_
    · refine .trans ?_ (flags_neg (wide w) v _)
      cases w <;> rfl
    · rintro m rfl v t -
      exact left _ rfl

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
