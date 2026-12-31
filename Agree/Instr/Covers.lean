module

public import Agree.Model.Rules

/-!
# What it means that an instruction agrees, and the first instructions

`Covers` says that every outcome of an instruction in Rattle's model is one that Kraken's model leaves open. Each kind
of instruction has a lemma `covers_…`, and `Agree/Instr/All.lean` puts them together. This file proves the ones that
the others are modelled on: `mov` with any operands, so loads and stores (`covers_mov`), and addition, subtraction and
logic, which update an operand and write flags (`At.update`, `covers_alu`). Logic leaves AF undefined.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation
  ShiftCountExpr)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop}

/-- The instruction is over, and its outcome in Rattle's model is one that Kraken's model has. -/
structure Ends (s : WpEnv) (W : BitVec 64 → Prop) (post : Kraken.MachineState MachineData → Prop)
    (r₀ : Regs) (x₀ : InstrState) (r : Regs) (x : InstrState) : Prop where
  saved : x.saved = x₀.saved
  only : r = withIntRegs r₀ (intRegs r.user)
  outcome : ∃ k pc, post ⟨k, pc⟩ ∧ Rel s W k (intRegs r.user) x.mem ∧ r.rip = pc.toBitVec

theorem Held.ends (h : Held s W p r₀ x₀ k r x) (a : post ⟨k, p.upper⟩) : Ends s W post r₀ x₀ r x :=
  ⟨h.saved, h.only, _, _, a, h.rel, h.rip⟩

/-- What Kraken's model says of an instruction at the addresses `p`. -/
abbrev outcomes [Labels] (op : Operation w) (p : Std.Rco Int64) (k : MachineData) : Effects :=
  op.interp p k (fun data => .done ⟨data, p.upper⟩) fun target data => .done ⟨data, target⟩

/-- The count of a shift is a number, and not zero once it is masked. -/
def Counts (w : Width) : ShiftCountExpr → Prop
  | .imm8 (.int64 v) => (v.toBitVec.take 8).toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f) ≠ 0
  | _ => False

/-- On some processors a page fault leaves behind the flags that an update of memory was about to set.
This says which flags `f` may be left behind in place of `old`. None of these instructions reads a flag
that it may have changed, so running it again gives the same result. In Rattle's model a shift by CL,
or by zero, leaves no new flags behind. -/
def LeftBehind : Operation w → (old f : Flags) → Prop
  | .add (.mem _) _, old, f | .sub (.mem _) _, old, f | .and (.mem _) _, old, f
  | .or (.mem _) _, old, f | .xor (.mem _) _, old, f | .neg (.mem _), old, f => f.df = old.df
  | .shl (.mem _) c, old, f | .shr (.mem _) c, old, f | .sar (.mem _) c, old, f =>
    Counts w c ∧ f.df = old.df
  | .inc (.mem _), old, f | .dec (.mem _), old, f => f.df = old.df ∧ f.cf = old.cf
  | _, _, _ => False

/-- **Kraken's model of `op` covers Rattle's model of `i`** in states that satisfy `pre`. Take states
that agree, and suppose that
every outcome Kraken's model leaves open satisfies `post` and writes only bytes in `W`. Then every
outcome of Rattle's model agrees with one that satisfies `post`.

This is about outcomes other than one: in Rattle's model an access to a mapped address may raise a page
fault, after which the instruction starts again. `At` assumes that such a fault is accepted if registers
and memory are as the instruction found them, but for flags that `LeftBehind` names. The cycle
(`Agree/Process/Step`) and the run (`Agree/Process/Run`) show that the restart is harmless. -/
def CoversWhen [Labels] (pre : MachineData → Prop) (p : Std.Rco Int64) (op : Operation w)
    (i : Instr) : Prop :=
  ∀ (s : WpEnv) (late : Flags → Prop) (W : BitVec 64 → Prop) (post) (k : MachineData) (r : Regs)
    (x : InstrState), pre k → At s late W p r x k r x → (∀ f, LeftBehind op r.flags f → late f) →
    Allows W post (outcomes op p k) →
    s.Runs i.dispatch r x fun _ r' y => Ends s W post r x r' y

/-- `CoversWhen` in every state. So it too is about the outcomes other than a page fault on a mapped
address, after which the instruction starts again. -/
def Covers [Labels] (p : Std.Rco Int64) (op : Operation w) (i : Instr) : Prop :=
  ∀ (s : WpEnv) (late : Flags → Prop) (W : BitVec 64 → Prop) (post) (k : MachineData) (r : Regs)
    (x : InstrState), At s late W p r x k r x → (∀ f, LeftBehind op r.flags f → late f) →
    Allows W post (outcomes op p k) →
    s.Runs i.dispatch r x fun _ r' y => Ends s W post r x r' y

theorem Covers.when [Labels] {op : Operation w} {i : Instr} (h : Covers p op i)
    (pre : MachineData → Prop) : CoversWhen pre p op i :=
  fun s late W post k r x _ => h s late W post k r x

/-! ## Source operands -/

section
variable [Labels]

def constant (p : Std.Rco Int64) (w : Width) (v : Kraken.X64.ConstExpr) : w.type :=
  (v.interp! p).toBitVec.truncate _

/-- Two operands. At most one of them is in memory. -/
def twoOperands (p : Std.Rco Int64) : RegOrMem w → Operand w → Option (TwoOperands (size w))
  | .reg d, .regOrMem (.reg g) => some (.reg (reg d) (.reg (reg g)))
  | .reg d, .regOrMem (.mem e) => some (.reg (reg d) (.mem (address p e)))
  | .reg d, .imm v => some (.reg (reg d) (.imm (word (constant p w v))))
  | .mem e, .regOrMem (.reg g) => some (.mem (address p e) (.reg (reg g)))
  | .mem e, .imm v => some (.mem (address p e) (.imm (word (constant p w v))))
  | .mem _, .regOrMem (.mem _) => none

def FineSource : Operand w → Prop
  | .regOrMem o => Fine o
  | .imm _ => True

theorem twoOperands_left {d : RegOrMem w} {o : Operand w} {t : TwoOperands (size w)}
    (e : twoOperands p d o = some t) : t.left = regMem p d := by
  unfold twoOperands at e
  split at e <;> cases e <;> rfl

theorem At.right (h : At s late W p r₀ x₀ k r x) {d : RegOrMem w} {o : Operand w}
    {t : TwoOperands (size w)} (e : twoOperands p d o = some t) (ok : FineSource o)
    {ret : w.type → MachineData → Effects} (a : Allows W post (o.interp k p ret))
    {Q : Bits (size w).bits → Regs → InstrState → Prop}
    (K : ∀ v y, At s late W p r₀ x₀ k r y → Allows W post (ret v k) → Q (word v) r y) :
    s.Runs t.readRight r x Q := by
  unfold twoOperands at e
  split at e <;> cases e
  · exact h.readReg _ (K _ _ h a)
  · exact h.readMem ok a K
  · exact .done rfl (K _ _ h a)
  · exact h.readReg _ (K _ _ h a)
  · exact .done rfl (K _ _ h a)

/-- Reading two operands in either order comes to the same, as at most one is in memory. -/
theorem swap {d : RegOrMem w} {o : Operand w} {t : TwoOperands (size w)}
    (e : twoOperands p d o = some t) {ret : w.type → w.type → MachineData → Effects}
    (a : Allows W post (d.interp k p fun v k => o.interp k p fun b k => ret v b k)) :
    Allows W post (o.interp k p fun b k => d.interp k p fun v k => ret v b k) := by
  unfold twoOperands at e
  split at e <;> first | exact a | cases e

/-! ## Moves -/

theorem covers_mov {d : RegOrMem w} {o : Operand w} {t : TwoOperands (size w)}
    (e : twoOperands p d o = some t) (ok : Fine d) (ok' : FineSource o) :
    Covers p (.mov d o) (.move (.mov (size w) t)) := by
  intro s late W post k r x h _ a
  refine .bind (.done rfl ?_)
  refine .bind (h.right e ok' a fun v y h a => ?_)
  rw [twoOperands_left e]
  exact h.write ok a fun k' r' z h _ a => h.ends a

/-! ## Updates -/

/-- The flags of Kraken's model in the registers of Rattle's. -/
def statusOf (f : Flags) : StatusFlags := ⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩

/-- `write` leaves flags that `T` allows, and does nothing else. -/
def Writes (s : WpEnv) (old : Flags) (write : Sem Unit) (T : StatusFlags → Prop) : Prop :=
  ∀ (r : Regs) (x : InstrState) (Q : Unit → Regs → InstrState → Prop), r.flags = old →
    (∀ t, T t → Q () { r with flags := flagsOf t old.df } x) → s.Runs write r x Q

/-- `Ndd.modifyWithFlags`, for an update that ends the instruction. `T v` says which flags Kraken's
model leaves possible for the old value `v`. -/
theorem At.update (h : At s late W p r₀ x₀ k r x) {d : RegOrMem w} (ok : Fine d)
    {ret : w.type → MachineData → Effects} (a : Allows W post (d.interp k p ret))
    {f : Bits (size w).bits → Bits (size w).bits} {g : w.type → w.type}
    (same : ∀ v, f (word v) = word (g v)) {T : w.type → StatusFlags → Prop}
    (some : ∀ v, ∃ t, T v t)
    (step : ∀ v, Allows W post (ret v k) → ∀ t, T v t →
      Allows W post (MachineData.set { k with status := t } d (g v) p fun data =>
        .done ⟨data, p.upper⟩))
    {flags : (old new : Bits (size w).bits) → Sem Unit}
    (writes : ∀ v, Writes s r.flags (flags (word v) (word (g v))) (T v))
    (left : ∀ e, d = .mem e → ∀ v t, T v t → late (flagsOf t r.flags.df)) :
    s.Runs (Ndd.modifyWithFlags (.inPlace ((regMem p d).rmwDest .unlocked)) f flags) r x
      fun _ r' y => Ends s W post r₀ x₀ r' y := by
  have own : ∀ e, d = .mem e → ∀ i, i < w.bytes →
      W ((e.interp k.regs p).zeroExtend 64 + BitVec.ofNat 64 i) := by
    rintro e rfl
    have ⟨v, here, a⟩ := Allows.load a
    have ⟨t, possible⟩ := some v
    exact own_of h.rel.mem here (Allows.store (post := post) (k := { k with status := t }) (v := g v)
      (ret := fun data => .done ⟨data, p.upper⟩)
      (step v a t possible)).2.1
  have finish {y} (h : At s late W p r₀ x₀ k r y) :
      s.Runs (do
        let a ← (((regMem p d).rmwDest .unlocked).modify f)
        flags a (f a)) r y fun _ r' y => Ends s W post r₀ x₀ r' y := by
    refine .bind (h.modify ok a same some step fun v k' r' z h' status df rest => ?_)
    rw [same]
    have old : r'.flags = r.flags := by
      rw [show r'.flags = _ from h'.rel.flags, show r.flags = _ from h.rel.flags, status, df]
    refine writes v r' z _ old fun t possible => ?_
    refine (h'.setFlags (status := t) ?_).ends (rest t possible)
    rw [← old, show r'.flags = _ from h'.rel.flags]
    rfl
  refine .bind ?_
  cases d with
  | reg g => exact .done rfl (finish h)
  | mem e =>
    refine h.flagsFirst ok a own (fun v y => ?_) fun y h => finish h
    rw [same]
    exact writes v r y _ rfl fun t possible => ⟨rfl, _, left e rfl v t possible, rfl⟩

/-- Flags that are defined. -/
theorem writes_exact {old : Flags} {set : Flags → Flags} {t : StatusFlags}
    (e : set old = flagsOf t old.df) : Writes s old (FlagChange.exact set).write (· = t) := by
  rintro r x Q rfl K
  refine .done rfl ?_
  have := K t rfl
  rwa [← e] at this

theorem writes_mono {old : Flags} {write : Sem Unit} {T T' : StatusFlags → Prop}
    (h : Writes s old write T) (le : ∀ t, T t → T' t) : Writes s old write T' :=
  fun r x Q e K => h r x Q e fun t ok => K t (le t ok)

theorem set_get (f : Flags) (b : Bool) {g g' : Flag} (other : g' ≠ g) :
    (f.set b g).get g' = f.get g' := by
  cases g <;> cases g' <;> first | rfl | exact absurd rfl other

theorem set_df (f : Flags) (b : Bool) (g : Flag) : (f.set b g).df = f.df := by cases g <;> rfl

/-- Undefined flags take any values, and the other flags stay. -/
theorem runs_undefine {u : ChipResult} {n : Nat} {operands : List (Bits n)} {free : List Flag}
    {Q : Unit → Regs → InstrState → Prop}
    (K : ∀ f : Flags, f.df = r.flags.df → (∀ g, g ∉ free → f.get g = r.flags.get g) →
      Q () { r with flags := f } x) : s.Runs (Sem.undefine u operands free) r x Q := by
  refine .bind (Runs.shows fun open' => ?_)
  cases open'
  · refine .bind (.done rfl (.bind (.done rfl ?_)))
    generalize Flags.ofBits _ = own
    induction free generalizing r with
    | nil => exact K _ rfl fun _ _ => rfl
    | cons g free ih =>
      refine ih (r := { r with flags := r.flags.set (own.get g) g }) fun f df keep =>
        K f (df.trans (set_df ..)) fun g' out => ?_
      rw [List.mem_cons, not_or] at out
      rw [keep g' out.2]
      exact set_get _ _ out.1
  · show s.Runs (Sem.forM _ free) r x Q
    induction free generalizing r with
    | nil => exact K _ rfl fun _ _ => rfl
    | cons g free ih =>
      refine ⟨trivial, fun v _ => ?_⟩
      refine ih (r := { r with flags := r.flags.set (v != 0) g }) fun f df keep =>
        K f (df.trans (set_df ..)) fun g' out => ?_
      rw [List.mem_cons, not_or] at out
      rw [keep g' out.2]
      exact set_get _ _ out.1

/-- Flags of which some are undefined. -/
theorem writes_leaving {old : Flags} {set : Flags → Flags} {free : List Flag} {u : ChipResult}
    {n : Nat} {operands : List (Bits n)} (df : (set old).df = old.df) :
    Writes s old (FlagChange.leaving set free u operands).write fun t =>
      ∀ g, g ∉ free → (flagsOf t old.df).get g = (set old).get g := by
  rintro r x Q rfl K
  refine .bind (.done rfl (runs_undefine fun f df' keep => ?_))
  have := K (statusOf f) keep
  rwa [show flagsOf (statusOf f) r.flags.df = f by rw [← df, ← df']; rfl] at this

/-! ## Addition, subtraction and logic -/

/-- The operands of an update, without the LOCK prefix. -/
def updates (p : Std.Rco Int64) (d : RegOrMem w) (o : Operand w) : Option (RmwOperands (size w)) :=
  match twoOperands p d o with
  | some (.reg d o) => some (.reg d o)
  | some (.mem a o) => some (.mem .unlocked a o)
  | none => none

theorem updates_some {d : RegOrMem w} {o : Operand w} {t : RmwOperands (size w)}
    (e : updates p d o = some t) : ∃ u, twoOperands p d o = some u ∧
      Ndd.readSource (.inPlace t) = u.readRight ∧
      Ndd.dest (.inPlace t) = .inPlace ((regMem p d).rmwDest .unlocked) := by
  unfold updates at e
  split at e
  · rename_i d' o' e'
    cases e
    exact ⟨_, e', rfl, by rw [← twoOperands_left e']; rfl⟩
  · rename_i a o' e'
    cases e
    exact ⟨_, e', rfl, by rw [← twoOperands_left e']; rfl⟩
  · cases e

/-- `add`, `sub`, `and`, `or` and `xor`. -/
def aluOp : AluOp → RegOrMem w → Operand w → Operation w
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor

theorem wide (w : Width) : 5 ≤ w.bits := by cases w <;> decide

theorem word_flags {f : {n : Nat} → Bits n → Bits n → Bits n → Flags} {a b c : w.type} :
    f (word a) (word b) (word c) = f (n := w.bits) a b c := by cases w <;> rfl

theorem word_map {f : {n : Nat} → Bits n → Bits n → Bits n} {a b : w.type} :
    f (word a) (word b) = word (f (n := w.bits) a b) := by cases w <;> rfl

/-- The flags after a logic instruction with the result `v`. -/
def logicStatus (v : w.type) (af : Bool) : StatusFlags := .from_result v { cf := false, of := false, af }

theorem logic_writes {u : ChipResult} {v : w.type} {old : Flags} {n : Nat} {operands : List (Bits n)} :
    Writes s old (FlagChange.leaving (fun f => { resultFlags (word v) f with cf := false, of := false })
      [.af] u operands).write
      fun t => ∃ af, t = logicStatus v af := by
  refine writes_mono (writes_leaving rfl) fun t keep => ⟨t.af, ?_⟩
  have e : resultFlags (word v) old = resultFlags v old := by cases w <;> rfl
  rw [e] at keep
  have := flags_logic v t.af old
  have cf := keep .cf (by simp)
  have pf := keep .pf (by simp)
  have zf := keep .zf (by simp)
  have sf := keep .sf (by simp)
  have of := keep .of (by simp)
  have h (g) : (flagsOf (.from_result v { cf := false, of := false, af := t.af }) old.df).get g =
      (flagsOf t old.df).get g := by
    rw [← this]
    cases g <;> first | exact cf.symm | exact pf.symm | exact zf.symm | exact sf.symm | exact of.symm | rfl
  exact congr (congr (congr (congr (congr (congrArg StatusFlags.mk (h .cf)) (h .pf)) (h .af)) (h .zf))
    (h .sf)) (h .of) |>.symm

/-- `and`, `or` and `xor` differ only in the operation on the bits, `f`. AF is left undefined. -/
theorem At.runs_logic {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop}
    {post : Kraken.MachineState MachineData → Prop} {k : MachineData} {r : Regs} {x : InstrState}
    (h : At s late W p r x k r x) {d : RegOrMem w} {o : Operand w} {t : TwoOperands (size w)}
    (e : twoOperands p d o = some t) (ok : Fine d) (ok' : FineSource o)
    (left : ∀ m, d = .mem m → ∀ f, f.df = r.flags.df → late f)
    {f : {n : Nat} → Bits n → Bits n → Bits n}
    (same : ∀ a b : w.type, f (word a) (word b) = word (f (n := w.bits) a b))
    (a : Allows W post (d.interp k p fun v k => o.interp k p fun b k => .undefined fun af =>
      MachineData.set { k with status := logicStatus (f (n := w.bits) v b) af } d (f (n := w.bits) v b) p
        fun data => .done ⟨data, p.upper⟩)) :
    s.Runs t.readRight r x fun b r₁ y => s.Runs
      (Ndd.modifyWithFlags (.inPlace ((regMem p d).rmwDest .unlocked)) (fun a => f a b) fun _ x =>
        (FlagChange.leaving (fun f => { resultFlags x f with cf := false, of := false }) [.af] .logic [x]).write)
      r₁ y fun _ r' y => Ends s W post r x r' y := by
  refine h.right e ok' (swap e (ret := fun v b k => .undefined fun af =>
    MachineData.set { k with status := logicStatus (f (n := w.bits) v b) af } d (f (n := w.bits) v b) p
      fun data => .done ⟨data, p.upper⟩) a) fun b y h a => ?_
  refine h.update ok a (g := fun v => f (n := w.bits) v b)
    (T := fun v t => ∃ af, t = logicStatus (f (n := w.bits) v b) af)
    (fun v => same v b) (fun v => ⟨_, false, rfl⟩) ?_ (fun v => logic_writes) ?_
  · rintro v a t ⟨af, rfl⟩
    exact a af
  · rintro m e v t -
    exact left m e _ rfl

/-- An instruction with a source and a destination that is updated. -/
theorem covers_alu {op : AluOp} {d : RegOrMem w} {o : Operand w} {t : RmwOperands (size w)}
    (e : updates p d o = some t) (ok : Fine d) (ok' : FineSource o) :
    Covers p (aluOp op d o) (.arithmetic (.alu op (size w) (.inPlace t) .set)) := by
  intro s late W post k r x h left a
  obtain ⟨u, e, source, dest⟩ := updates_some e
  refine .bind (.done rfl (.bind ?_))
  rw [source, dest]
  have behind : ∀ m, d = .mem m → ∀ f, f.df = r.flags.df → late f := by
    rintro m rfl f same
    exact left f (by cases op <;> exact same)
  cases op with
  | add =>
    refine h.right e ok' a fun b y h a => ?_
    refine h.update ok a (g := fun v => b + v) (T := fun v t => t = .from_result (b + v) _)
      (fun v => ?_) (fun v => ⟨_, rfl⟩) (fun v a t possible => possible ▸ a) (fun v => ?_) ?_
    · exact (word_map (f := (· + ·))).trans (congrArg word (BitVec.add_comm v b))
    · refine writes_exact ((word_flags (f := (addFlags · · · _))).trans ?_)
      rw [BitVec.add_comm b v]
      exact (flags_add (wide w) b v _).trans (by rw [BitVec.add_comm b v])
    · exact fun m e v t _ => behind m e _ rfl
  | sub =>
    refine h.right e ok' a fun b y h a => ?_
    refine h.update ok a (g := fun v => v - b) (T := fun v t => t = .from_result (v - b) _)
      (fun v => word_map (f := (· - ·))) (fun v => ⟨_, rfl⟩)
      (fun v a t possible => possible ▸ a) (fun v => ?_) ?_
    · exact writes_exact ((word_flags (f := (subFlags · · · _))).trans (flags_sub (wide w) v b _))
    · exact fun m e v t _ => behind m e _ rfl
  | and => exact h.runs_logic e ok ok' behind (f := (· &&& ·)) (fun _ _ => word_map (f := (· &&& ·))) a
  | or => exact h.runs_logic e ok ok' behind (f := (· ||| ·)) (fun _ _ => word_map (f := (· ||| ·))) a
  | xor => exact h.runs_logic e ok ok' behind (f := (· ^^^ ·)) (fun _ _ => word_map (f := (· ^^^ ·))) a

end
end Agree
