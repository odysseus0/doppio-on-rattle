module

public import Agree.ConverseDefinite

/-!
# Undefined flags

Logic, shifts, `mul`, `imul`, `div` and `bsr` leave flags undefined. Kraken's model lets each undefined flag take any
value, whatever the others are. Rattle's model does the same on a processor that is known only from its manual (`Frees`,
`loose_of_manual`), and for `bsr` on an AMD one (`ScansAsAmd`). So there the two models allow the same outcomes.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation ShiftCountExpr)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x y : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop} {m : Kraken.MachineState MachineData}

/-! ## Any values for undefined flags -/

theorem flags_ext {f g : Flags} (same : ∀ a, f.get a = g.get a) (df : f.df = g.df) : f = g := by
  have cf := same .cf
  have pf := same .pf
  have af := same .af
  have zf := same .zf
  have sf := same .sf
  have of := same .of
  cases f; cases g
  simp_all [Flags.get]

theorem get_set_other (f : Flags) (b : Bool) {g g' : Flag} (other : g' ≠ g) : (f.set b g).get g' = f.get g' := by
  cases g <;> cases g' <;> first | rfl | exact absurd rfl other

theorem get_set (f : Flags) (b : Bool) (g : Flag) : (f.set b g).get g = b := by cases g <;> rfl

/-- The processor may give an undefined flag any value. -/
def Frees (s : WpEnv) (u : ChipResult) : Prop := (s.config.cfg.profile (.free u)).admits true

theorem can_shows {d : Choice} {b : Bool} (ok : (s.config.cfg.profile d).admits b)
    (calm : x.delayed = false) {Q : Bool → Regs → InstrState → Prop} (q : Q b r x) :
    Can s (Sem.shows d) r x Q := ⟨b, r, x, .choice ok .ret, calm, q⟩

theorem can_anyBool (b : Bool) (calm : x.delayed = false) {Q : Bool → Regs → InstrState → Prop}
    (q : Q b r x) : Can s Sem.anyBool r x Q := by
  cases b with
  | true => exact ⟨true, r, x, .any (v := 1) (Nat.le_refl _) .ret, calm, q⟩
  | false => exact ⟨false, r, x, .any (v := 0) (Nat.zero_le _) .ret, calm, q⟩

/-- **Every combination of values of the undefined flags is possible.** -/
theorem can_undefine {u : ChipResult} {n : Nat} {operands : List (Bits n)} {free : List Flag} {f : Flags}
    (frees : Frees s u) (calm : x.delayed = false) (df : f.df = r.flags.df)
    (keep : ∀ g, g ∉ free → f.get g = r.flags.get g) :
    Can s (Sem.undefine u operands free) r x fun _ r' y => x = y ∧ { r with flags := f } = r' := by
  refine .bind (can_shows (Q := fun b r' y => true = b ∧ r = r' ∧ x = y) frees calm ⟨rfl, rfl, rfl⟩) ?_
  rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
  show Can s (Sem.forM _ free) r x _
  induction free generalizing r with
  | nil =>
    refine .done rfl calm ⟨rfl, ?_⟩
    rw [flags_ext (fun g => keep g (List.not_mem_nil)) df]
  | cons g free ih =>
    refine .bind (Q := fun _ r' y => x = y ∧ { r with flags := r.flags.set (f.get g) g } = r')
      (.bind (can_anyBool (Q := fun b r' y => f.get g = b ∧ r = r' ∧ x = y) (f.get g) calm ⟨rfl, rfl, rfl⟩) ?_) ?_
    · rintro _ _ _ calm ⟨rfl, rfl, rfl⟩
      exact .done rfl calm ⟨rfl, rfl⟩
    · rintro _ _ _ _ ⟨rfl, rfl⟩
      refine ih (r := { r with flags := r.flags.set (f.get g) g }) (df.trans (by cases g <;> rfl)) fun g' out => ?_
      by_cases e : g' = g
      · subst e; exact (get_set ..).symm
      · rw [get_set_other _ _ e]
        exact keep g' (by simp [e, out])

/-- `write` may leave any flags that `T` allows, and does nothing else. `Writes` says that it leaves no others. -/
def Sets (s : WpEnv) (old : Flags) (write : Sem Unit) (T : StatusFlags → Prop) : Prop :=
  ∀ (r : Regs) (x : InstrState) (t : StatusFlags), r.flags = old → T t → x.delayed = false →
    Can s write r x fun _ r' y => x = y ∧ { r with flags := flagsOf t old.df } = r'

theorem sets_leaving {old : Flags} {set : Flags → Flags} {free : List Flag} {u : ChipResult} {n : Nat}
    {operands : List (Bits n)} (frees : Frees s u) (df : (set old).df = old.df) :
    Sets s old (FlagChange.leaving set free u operands).write fun t =>
      ∀ g, g ∉ free → (flagsOf t old.df).get g = (set old).get g := by
  rintro r x t rfl ok calm
  refine .step rfl ?_
  exact can_undefine (r := { r with flags := set r.flags }) frees calm df.symm ok

theorem Sets.mono {old : Flags} {write : Sem Unit} {T T' : StatusFlags → Prop} (h : Sets s old write T)
    (le : ∀ t, T' t → T t) : Sets s old write T' := fun r x t e ok => h r x t e (le t ok)

/-- The flags are the last thing that an instruction writes. -/
theorem Held.reach (h : Held s W p r₀ x₀ k r x) (calm : x.delayed = false) {write : Sem Unit}
    {T : StatusFlags → Prop} (sets : Sets s r.flags write T) {t : StatusFlags} (ok : T t)
    (a : post ⟨{ k with status := t }, p.upper⟩) :
    Can s write r x fun _ r' y => Ends s W post r₀ x₀ r' y := by
  refine (sets r x t rfl ok calm).mono ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine (h.setFlags (status := t) ?_).ends a
  rw [show r.flags = _ from h.rel.flags]
  rfl

theorem logic_sets {v : w.type} {old : Flags} {n : Nat} {operands : List (Bits n)}
    (frees : Frees s .logic) :
    Sets s old (FlagChange.leaving (fun f => { resultFlags (word v) f with cf := false, of := false })
      [.af] .logic operands).write
      fun t => ∃ af, t = .from_result v { cf := false, of := false, af } := by
  refine (sets_leaving frees rfl).mono ?_
  rintro _ ⟨af, rfl⟩ g other
  have e : resultFlags (word v) old = resultFlags v old := by cases w <;> rfl
  rw [e, ← flags_logic v af old]
  cases g <;> first | rfl | exact absurd (List.mem_singleton.2 rfl) other

/-! ## One choice in Kraken's model -/

section
variable [Labels]

/-- `T c` is the rest of Kraken's instruction once what it leaves open is chosen, `c`. If some choice leads to `m`
for the value read, then it does for the instruction. -/
theorem pick_interp {γ : Type} {o : RegOrMem w} {ret : w.type → MachineData → Effects}
    {T : γ → w.type → MachineData → Effects} (a : Allows W (fun _ => True) (o.interp k p ret))
    (h : Leaves (o.interp k p ret) m)
    (sub : ∀ v, Allows W (fun _ => True) (ret v k) → Leaves (ret v k) m → ∃ c, Allows W (· = m) (T c v k)) :
    ∃ c, Allows W (· = m) (o.interp k p (T c)) := by
  rcases interp_known o k p with ⟨v, known⟩ | none
  · have ⟨c, e⟩ := sub v (((known ret).1 _ _).1 a) (((known ret).2 _).1 h)
    exact ⟨c, ((known (T c)).1 _ _).2 e⟩
  · exact ((none ret W (fun _ => True) m).1 a).elim

theorem pick_source {γ : Type} {o : Operand w} {ret : w.type → MachineData → Effects}
    {T : γ → w.type → MachineData → Effects} (a : Allows W (fun _ => True) (o.interp k p ret))
    (h : Leaves (o.interp k p ret) m)
    (sub : ∀ v, Allows W (fun _ => True) (ret v k) → Leaves (ret v k) m → ∃ c, Allows W (· = m) (T c v k)) :
    ∃ c, Allows W (· = m) (o.interp k p (T c)) := by
  rcases source_known o k p with ⟨v, known⟩ | none
  · have ⟨c, e⟩ := sub v (((known ret).1 _ _).1 a) (((known ret).2 _).1 h)
    exact ⟨c, ((known (T c)).1 _ _).2 e⟩
  · exact ((none ret W (fun _ => True) m).1 a).elim

/-- `Ndd.modifyWithFlags`, for an update that ends the instruction, may leave the flags `t v` for the old value `v`. -/
theorem At.attain (h : At s (fun _ => True) W p r₀ x₀ k r x) (strict : Strict s) (calm : x.delayed = false)
    {d : RegOrMem w} (ok : Fine d) {ret : w.type → MachineData → Effects}
    (a : Allows W post (d.interp k p ret)) {f : Bits (size w).bits → Bits (size w).bits}
    {g : w.type → w.type} (same : ∀ v, f (word v) = word (g v)) {T : w.type → StatusFlags → Prop}
    (t : w.type → StatusFlags) (possible : ∀ v, T v (t v))
    (step : ∀ v, Allows W post (ret v k) →
      Allows W post (MachineData.set { k with status := t v } d (g v) p fun data => .done ⟨data, p.upper⟩))
    {flags : (old new : Bits (size w).bits) → Sem Unit}
    (writes : ∀ v, Writes s r.flags (flags (word v) (word (g v))) (T v))
    (sets : ∀ v, Sets s r.flags (flags (word v) (word (g v))) (T v)) :
    Can s (Ndd.modifyWithFlags (.inPlace ((regMem p d).rmwDest .unlocked)) f flags) r x
      fun _ r' y => Ends s W post r₀ x₀ r' y := by
  have own : ∀ e, d = .mem e → ∀ i, i < w.bytes →
      W ((e.interp k.regs p).zeroExtend 64 + BitVec.ofNat 64 i) := by
    rintro e rfl
    have ⟨v, here, a⟩ := Allows.load a
    exact own_of h.rel.mem here (Allows.store (post := post) (k := { k with status := t v }) (v := g v)
      (ret := fun data => .done ⟨data, p.upper⟩) (step v a)).2.1
  have finish {y} (h : At s (fun _ => True) W p r₀ x₀ k r y) (calm : y.delayed = false) :
      Can s (do
        let a ← (((regMem p d).rmwDest .unlocked).modify f)
        flags a (f a)) r y fun _ r' y => Ends s W post r₀ x₀ r' y := by
    refine .bind (Q := fun u r' z => ∃ v k', u = word v ∧ Held s W p r₀ x₀ k' r' z ∧ k'.status = k.status ∧
      k'.df = k.df ∧ post ⟨{ k' with status := t v }, p.upper⟩) (.of_runs strict calm ?_) ?_
    · exact h.modify ok a same (T := fun v u => u = t v) (next := fun data => .done ⟨data, p.upper⟩)
        (fun v => ⟨_, rfl⟩) (fun v a u e => e ▸ step v a)
        fun v k' r' z h' status df rest => ⟨v, k', rfl, h', status, df, rest _ rfl⟩
    · rintro _ r' z calm ⟨v, k', rfl, h', status, df, a⟩
      rw [same]
      have old : r'.flags = r.flags := by
        rw [show r'.flags = _ from h'.rel.flags, show r.flags = _ from h.rel.flags, status, df]
      exact h'.reach calm (old ▸ sets v) (possible v) a
  refine .bind (Q := fun _ r' y => r = r' ∧ At s (fun _ => True) W p r₀ x₀ k r y) (.of_runs strict calm ?_) ?_
  · cases d with
    | reg g => exact .done rfl ⟨rfl, h⟩
    | mem e =>
      refine h.flagsFirst ok a own (fun v y => ?_) fun y h => ⟨rfl, h⟩
      rw [same]
      exact writes v r y _ rfl fun t possible => ⟨rfl, _, trivial, rfl⟩
  · rintro _ _ y calm ⟨rfl, h⟩
    exact finish h calm

/-! ## Logic -/

/-- The flags after a logic instruction with the result `v`. -/
def logicStatus (v : w.type) (af : Bool) : StatusFlags := .from_result v { cf := false, of := false, af }

theorem At.logic (h : At s (fun _ => True) W p r x k r x) (strict : Strict s) (calm : x.delayed = false)
    (frees : Frees s .logic) {d : RegOrMem w} {o : Operand w} {t : RmwOperands (size w)}
    (e : updates p d o = some t) (ok : Fine d) (ok' : FineSource o)
    {f : {n : Nat} → Bits n → Bits n → Bits n}
    (same : ∀ a b : w.type, f (word a) (word b) = word (f (n := w.bits) a b))
    (a : Allows W (fun _ => True) (d.interp k p fun v k => o.interp k p fun b k => .undefined fun af =>
      MachineData.set { k with status := logicStatus (f (n := w.bits) v b) af } d (f (n := w.bits) v b) p
        fun data => .done ⟨data, p.upper⟩))
    (left : Leaves (d.interp k p fun v k => o.interp k p fun b k => .undefined fun af =>
      MachineData.set { k with status := logicStatus (f (n := w.bits) v b) af } d (f (n := w.bits) v b) p
        fun data => .done ⟨data, p.upper⟩) m) :
    Can s (do
      let b ← Ndd.readSource (.inPlace t)
      Ndd.modifyWithFlags (Ndd.dest (.inPlace t)) (fun a => f a b) fun _ x =>
        (FlagChange.leaving (fun f => { resultFlags x f with cf := false, of := false }) [.af] .logic
          [x]).write) r x fun _ r' y => Ends s W (· = m) r x r' y := by
  obtain ⟨u, e, source, dest⟩ := updates_some e
  rw [source, dest]
  have ⟨af, a⟩ : ∃ af, Allows W (· = m) (d.interp k p fun v k => o.interp k p fun b k =>
      MachineData.set { k with status := logicStatus (f (n := w.bits) v b) af } d (f (n := w.bits) v b) p
        fun data => .done ⟨data, p.upper⟩) := by
    refine pick_interp (T := fun af v k => o.interp k p fun b k =>
      MachineData.set { k with status := logicStatus (f (n := w.bits) v b) af } d (f (n := w.bits) v b) p
        fun data => .done ⟨data, p.upper⟩) a left fun v a left => ?_
    refine pick_source a left fun b a left => ?_
    obtain ⟨af, left⟩ := left
    exact ⟨af, Single.allows (.set fun _ => .done) (a af) left⟩
  refine .bind (Q := fun b' r' y => ∃ b, word b = b' ∧ r = r' ∧ At s (fun _ => True) W p r x k r y ∧
    Allows W (· = m) (d.interp k p fun v k =>
      MachineData.set { k with status := logicStatus (f (n := w.bits) v b) af } d (f (n := w.bits) v b) p
        fun data => .done ⟨data, p.upper⟩)) (.of_runs strict calm ?_) ?_
  · exact h.right e ok' (swap e (ret := fun v b k =>
      MachineData.set { k with status := logicStatus (f (n := w.bits) v b) af } d (f (n := w.bits) v b) p
        fun data => .done ⟨data, p.upper⟩) a) fun b y h a => ⟨b, rfl, rfl, h, a⟩
  · rintro _ _ y calm ⟨b, rfl, rfl, h, a⟩
    exact h.attain strict calm ok a (g := fun v => f (n := w.bits) v b)
      (T := fun v t => ∃ af, t = logicStatus (f (n := w.bits) v b) af) (fun v => same v b)
      (fun v => logicStatus (f (n := w.bits) v b) af) (fun v => ⟨af, rfl⟩) (fun v a => a)
      (fun v => logic_writes) fun v => logic_sets frees

/-- **`and`, `or` and `xor`**: AF may take either value. -/
theorem attains_logic {op : AluOp} {d : RegOrMem w} {o : Operand w} {t : RmwOperands (size w)}
    (e : updates p d o = some t) (ok : Fine d) (ok' : FineSource o) (logic : op ≠ .add ∧ op ≠ .sub) :
    Attains (Frees · .logic) (fun _ => True) p (aluOp op d o)
      (.arithmetic (.alu op (size w) (.inPlace t) .set)) := by
  refine .intro (fun _ => id) fun s W k r x frees _ strict h calm says m left => ?_
  refine .step rfl ?_
  cases op with
  | add => exact absurd rfl logic.1
  | sub => exact absurd rfl logic.2
  | and => exact h.logic strict calm frees e ok ok' (f := (· &&& ·)) (fun a b => word_map (f := (· &&& ·))) says left
  | or => exact h.logic strict calm frees e ok ok' (f := (· ||| ·)) (fun a b => word_map (f := (· ||| ·))) says left
  | xor => exact h.logic strict calm frees e ok ok' (f := (· ^^^ ·)) (fun a b => word_map (f := (· ^^^ ·))) says left

/-- **`test`**: AF may take either value. -/
theorem attains_test {d : RegOrMem w} {o : Operand w} {i : RegImm (size w)}
    (e : regImm p o = some i) (ok : Fine d) :
    Attains (Frees · .logic) (fun _ => True) p (.test d o)
      (.arithmetic (.test (size w) (regMem p d) i)) := by
  refine .intro (fun _ => id) fun s W k r x frees _ strict h calm says m left => ?_
  refine .step rfl ?_
  replace says : Allows W (fun _ => True) (d.interp k p fun u k => o.interp k p fun v k => .undefined fun af =>
    .done ⟨{ k with status := logicStatus (u &&& v) af }, p.upper⟩) := says
  replace left : Leaves (d.interp k p fun u k => o.interp k p fun v k => .undefined fun af =>
    .done ⟨{ k with status := logicStatus (u &&& v) af }, p.upper⟩) m := left
  have ⟨af, a⟩ : ∃ af, Allows W (· = m) (d.interp k p fun u k => o.interp k p fun v k =>
      .done ⟨{ k with status := logicStatus (u &&& v) af }, p.upper⟩) := by
    refine pick_interp (T := fun af u k => o.interp k p fun v k =>
      .done ⟨{ k with status := logicStatus (u &&& v) af }, p.upper⟩) says left fun v a left => ?_
    refine pick_source a left fun b a left => ?_
    obtain ⟨af, left⟩ := left
    exact ⟨af, left.symm⟩
  refine .bind (Q := fun v' r' y => ∃ v, word v = v' ∧ r = r' ∧ At s (fun _ => True) W p r x k r y ∧
    Allows W (· = m) (o.interp k p fun b k => .done ⟨{ k with status := logicStatus (v &&& b) af }, p.upper⟩))
    (.of_runs strict calm (h.read ok a fun v y h a => ⟨v, rfl, rfl, h, a⟩)) ?_
  rintro _ _ y calm ⟨u, rfl, rfl, h, a⟩
  refine .bind (Q := fun v' r' z => ∃ v, word v = v' ∧ r = r' ∧ y = z ∧
    m = ⟨{ k with status := logicStatus (u &&& v) af }, p.upper⟩)
    (.of_runs strict calm (h.regImm e a fun v a => ⟨v, rfl, rfl, rfl, a.symm⟩)) ?_
  rintro _ _ _ calm ⟨v, rfl, rfl, rfl, rfl⟩
  rw [show word u &&& word v = word (u &&& v) from word_map (f := (· &&& ·))]
  exact h.reach calm (logic_sets frees) ⟨af, rfl⟩ rfl

end
end Agree
