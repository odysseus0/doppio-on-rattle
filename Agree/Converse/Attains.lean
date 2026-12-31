module

public import Agree.Instr.All

/-!
# The other direction: outcomes that Kraken's model leaves open

`Covers` says that Kraken's model allows whatever Rattle's allows. The converse is about single outcomes.
`Leaves` says which ones Kraken's model leaves open, and `Path` is one way through an instruction in Rattle's
model, step by step. `Attains` joins them: to every outcome that Kraken's model leaves open there is a way
through Rattle's instruction that ends in it.

If Kraken's model leaves only one outcome open, then the converse follows from `Covers`: Rattle's model always
has some way through (`path_of_wp`), and `Covers` says where it ends. That settles most instructions, with
operands in registers and in memory (`attains_definite`). The others leave flags undefined;
`Agree/Converse/Flags` treats them.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x y : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop} {m : Kraken.MachineState MachineData}
  {α β : Type}

/-! ## One way through an instruction in Rattle's model -/

/-- The computation may start in the state `x` and return `a` in the state `y`, without a page fault. Each step
answers one request as `UserAnswer` in Rattle's `Machine/Step` allows: a choice that the profile admits, the
translation of the address space, the bytes that the thread sees in memory. -/
inductive Path (s : WpEnv) (a : α) (y : InstrState) : Prog α → InstrState → Prop
  | ret : Path s a y (.ret a) y
  | any {n v k x} : v ≤ n → Path s a y (k v) x → Path s a y (.ask (.any n) k) x
  | choice {d b k x} : (s.config.cfg.profile d).admits b → Path s a y (k b) x →
      Path s a y (.ask (.choice d) k) x
  | translate {la acc k x} : Path s a y (k (s.space.translate la acc)) x →
      Path s a y (.ask (.translate la acc) k) x
  | fetch {loc k x} : Path s a y (k (some (loc.map x.mem.get))) x → Path s a y (.ask (.fetch loc) k) x
  | load {loc k x} : Path s a y (k (x.mem.read _ loc)) x → Path s a y (.ask (.load loc) k) x
  | store {kind bytes k x} : Path s a y (k ()) (x.write bytes) → Path s a y (.ask (.store kind bytes) k) x
  | rmw {who loc g k x} : Path s a y (k (x.mem.read _ loc)) (x.write (loc.place (g (x.mem.read _ loc)))) →
      Path s a y (.ask (.rmw who loc g) k) x
  | fence {f k x} : Path s a y (k ()) x → Path s a y (.ask (.fence f) k) x
  | persist {g k x} : Path s a y (k ()) { x with saved := g x.saved } → Path s a y (.ask (.persist g) k) x
  | changeTlb {v k x} : Path s a y (k ()) x → Path s a y (.ask (.changeTlb v) k) x
  | readMsr {index v k x} : s.config.admitsMsr index v → Path s a y (k v) x →
      Path s a y (.ask (.platform (.readMsr index)) k) x

/-- **What is proved of every outcome holds at the end of each path.** So a path is a real outcome for the
weakest precondition that `Covers` rests on. -/
theorem Path.wp {a : α} {Q : α → InstrState → Prop} {t : Prog α} (h : Path s a y t x)
    (w : s.Wp t x Q) : Q a y := by
  induction h with
  | ret => exact w
  | any le _ ih => exact ih (w.2 _ le)
  | choice ok _ ih => exact ih (w.2 _ ok)
  | translate _ ih => exact ih w.2.1
  | fetch _ ih => exact ih w.2.2
  | load _ ih =>
    rcases w.2 with ⟨_, w⟩ | w
    · exact ih (w _ fun _ _ => rfl)
    · exact ih (w _)
  | store _ ih => exact ih w.2.2
  | rmw _ ih => exact ih (w.2.2 _ fun _ _ => rfl)
  | fence _ ih | persist _ ih => exact ih w.2
  | changeTlb _ ih => exact ih (w.2 ())
  | readMsr ok _ ih => exact ih (w.2 _ ok)

theorem Path.bind {a : α} {b : β} {t : Prog α} {g : α → Prog β} {z : InstrState} (h : Path s a y t x)
    (h' : Path s b z (g a) y) : Path s b z (t.bind g) x := by
  induction h with
  | ret => exact h'
  | any le _ ih => exact .any le ih
  | choice ok _ ih => exact .choice ok ih
  | translate _ ih => exact .translate ih
  | fetch _ ih => exact .fetch ih
  | load _ ih => exact .load ih
  | store _ ih => exact .store ih
  | rmw _ ih => exact .rmw ih
  | fence _ ih => exact .fence ih
  | persist _ ih => exact .persist ih
  | changeTlb _ ih => exact .changeTlb ih
  | readMsr ok _ ih => exact .readMsr ok ih

/-- Only a page fault on a mapped address, after which the instruction starts again, is accepted. -/
def Strict (s : WpEnv) : Prop := ∀ e y, s.onFault e y → y.delayed = true

theorem admits_some (d : Choice) : ∃ b, (s.config.cfg.profile d).admits b := by
  cases s.config.cfg.profile d
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩
  · exact ⟨true, rfl⟩

/-- **There is a path**, if every outcome satisfies `Q` and the only faults are those that restart. -/
theorem path_of_wp {Q : α → InstrState → Prop} {t : Prog α} (strict : Strict s)
    (calm : x.delayed = false) (w : s.Wp t x Q) :
    ∃ a y, Path s a y t x ∧ y.delayed = false ∧ Q a y := by
  induction t generalizing x with
  | ret a => exact ⟨a, x, .ret, calm, w⟩
  | exit e =>
    cases e with
    | raise e => exact absurd (strict _ _ w) (by rw [calm]; decide)
    | _ => exact w.elim
  | ask q k ih =>
    obtain ⟨modelled, w⟩ := w
    cases q with
    | any n => exact have ⟨a, y, h, r⟩ := ih 0 calm (w 0 (Nat.zero_le _)); ⟨a, y, .any (Nat.zero_le _) h, r⟩
    | choice d =>
      have ⟨b, ok⟩ := admits_some (s := s) d
      exact have ⟨a, y, h, r⟩ := ih b calm (w b ok); ⟨a, y, .choice ok h, r⟩
    | translate la acc => exact have ⟨a, y, h, r⟩ := ih _ calm w.1; ⟨a, y, .translate h, r⟩
    | fetch loc => exact have ⟨a, y, h, r⟩ := ih _ calm w.2; ⟨a, y, .fetch h, r⟩
    | load loc =>
      have w : s.Wp (k (x.mem.read _ loc)) x Q := by
        rcases w with ⟨_, w⟩ | w
        · exact w _ fun _ _ => rfl
        · exact w _
      exact have ⟨a, y, h, r⟩ := ih _ calm w; ⟨a, y, .load h, r⟩
    | store kind bytes =>
      exact have ⟨a, y, h, r⟩ := ih () (x := x.write bytes) calm w.2; ⟨a, y, .store h, r⟩
    | rmw who loc g =>
      exact have ⟨a, y, h, r⟩ := ih _ (x := x.write _) calm (w.2 _ fun _ _ => rfl); ⟨a, y, .rmw h, r⟩
    | fence f => exact have ⟨a, y, h, r⟩ := ih () calm w; ⟨a, y, .fence h, r⟩
    | persist g =>
      exact have ⟨a, y, h, r⟩ := ih () (x := { x with saved := g x.saved }) calm w; ⟨a, y, .persist h, r⟩
    | changeTlb v => exact have ⟨a, y, h, r⟩ := ih () calm (w ()); ⟨a, y, .changeTlb h, r⟩
    | platform q =>
      cases q with
      | readMsr index =>
        have ok : s.config.admitsMsr index ((s.config.fixedMsr index).map (·.value)) := by
          unfold UserConfig.admitsMsr
          cases s.config.fixedMsr index <;> simp
        exact have ⟨a, y, h, r⟩ := ih _ calm (w _ ok); ⟨a, y, .readMsr ok h, r⟩
      | random | clock => exact w.elim
      | _ => exact modelled.elim
    | _ => exact modelled.elim

/-- `m` may end in a state that satisfies `Q`, without a page fault. `Runs` says that it always does. -/
def Can (s : WpEnv) (m : Sem α) (r : Regs) (x : InstrState) (Q : α → Regs → InstrState → Prop) : Prop :=
  ∃ a r' y, Path s (a, r') y (m s.env r) x ∧ y.delayed = false ∧ Q a r' y

namespace Can
variable {c : Sem α} {g : α → Sem β} {Q Q' : α → Regs → InstrState → Prop}

theorem bind {R : β → Regs → InstrState → Prop} (h : Can s c r x Q)
    (rest : ∀ a r' y, y.delayed = false → Q a r' y → Can s (g a) r' y R) : Can s (c >>= g) r x R := by
  obtain ⟨a, r', y, path, calm, q⟩ := h
  obtain ⟨b, r'', z, path', calm', q'⟩ := rest a r' y calm q
  exact ⟨b, r'', z, path.bind path', calm', q'⟩

theorem mono (h : Can s c r x Q) (le : ∀ a r' y, Q a r' y → Q' a r' y) : Can s c r x Q' :=
  have ⟨a, r', y, path, calm, q⟩ := h
  ⟨a, r', y, path, calm, le _ _ _ q⟩

/-- A computation that asks nothing. -/
theorem done {a : α} {r' : Regs} (e : c s.env r = .ret (a, r')) (calm : x.delayed = false)
    (q : Q a r' x) : Can s c r x Q := ⟨a, r', x, e ▸ .ret, calm, q⟩

/-- A first step that asks nothing. -/
theorem step {R : β → Regs → InstrState → Prop} {a : α} {r' : Regs} (e : c s.env r = .ret (a, r'))
    (h : Can s (g a) r' x R) : Can s (c >>= g) r x R := by
  obtain ⟨b, r'', z, path, calm, q⟩ := h
  refine ⟨b, r'', z, ?_, calm, q⟩
  exact Path.bind (a := (a, r')) (e ▸ .ret) path

/-- What always happens may happen. -/
theorem of_runs (strict : Strict s) (calm : x.delayed = false) (h : s.Runs c r x Q) : Can s c r x Q :=
  have ⟨(a, r'), y, path, calm, q⟩ := path_of_wp strict calm h
  ⟨a, r', y, path, calm, q⟩

/-- A first step after which the rest may end well, whatever the step did. -/
theorem via {R : β → Regs → InstrState → Prop} (strict : Strict s) (calm : x.delayed = false)
    (h : s.Runs c r x fun a r' y => y.delayed = false → Can s (g a) r' y R) : Can s (c >>= g) r x R :=
  (of_runs strict calm h).bind fun _ _ _ calm rest => rest calm

end Can

/-! ## The outcomes that Kraken's model leaves open -/

/-- `m` is an outcome that the tree of effects leaves open. A state in which Kraken's model says nothing, such as
a divide error or a load from an address outside its memory, has none. -/
def Leaves : Effects → Kraken.MachineState MachineData → Prop
  | .done a, m => m = a
  | @Kraken.Effects.undefined _ α _ ret, m => ∃ v : α, Leaves (ret v) m
  | .require_read_access _ ok, m | .require_write_access _ ok, m | .require_exec_access _ ok, m =>
    Leaves (ok ()) m
  | _, _ => False

theorem Allows.leaves {e : Effects} (a : Allows W post e) (h : Leaves e m) : post m := by
  induction e with
  | done => exact h ▸ a
  | undefined _ ih => obtain ⟨v, h⟩ := h; exact ih v (a v) h
  | require_read_access _ _ ih | require_exec_access _ _ ih => exact ih () a h
  | require_write_access _ _ ih => exact ih () a.2 h
  | _ => exact h.elim

/-- `Allows` for the outcomes that are open, where Kraken's model says something at all. -/
theorem Allows.only {e : Effects} (a : Allows W (fun _ => True) e) (h : ∀ m, Leaves e m → post m) :
    Allows W post e := by
  induction e with
  | done => exact h _ rfl
  | undefined _ ih => exact fun v => ih v (a v) fun m l => h m ⟨v, l⟩
  | require_read_access _ _ ih | require_exec_access _ _ ih => exact ih () a h
  | require_write_access _ _ ih => exact ⟨a.1, ih () a.2 h⟩
  | _ => exact a.elim

/-- At most one outcome is open. -/
def Single (e : Effects) : Prop := ∀ m m', Leaves e m → Leaves e m' → m = m'

theorem Single.done {a} : Single (.done a) := fun _ _ h h' => Eq.trans h (Eq.symm h')

theorem Single.allows {e : Effects} (one : Single e) (a : Allows W (fun _ => True) e) (h : Leaves e m) :
    Allows W (· = m) e := a.only fun m' h' => one m' m h' h

/-! ## The converse -/

section
variable [Labels]

/-- **Every outcome that Kraken's model leaves open for `op` is one that Rattle's model allows for `i`**, on the
processors `on` and in states that satisfy `pre`. Take states that agree, in which Kraken's model says something
(so memory operands are in its memory, and a division has a quotient). Then for each outcome `m` that it leaves
open there is a way through Rattle's instruction that ends in a state that agrees with `m`. -/
def Attains (on : WpEnv → Prop) (pre : MachineData → Prop) (p : Std.Rco Int64) (op : Operation w)
    (i : Instr) : Prop :=
  ∀ (s : WpEnv) (late : Flags → Prop) (W : BitVec 64 → Prop) (k : MachineData) (r : Regs)
    (x : InstrState), on s → pre k → At s late W p r x k r x → x.delayed = false →
    Allows W (fun _ => True) (outcomes op p k) → ∀ m, Leaves (outcomes op p k) m →
    Can s i.dispatch r x fun _ r' y => Ends s W (· = m) r x r' y

end

/-! ### Only restarts are accepted -/

/-- A path does not depend on the faults that are accepted. -/
theorem Path.other {E : Exception → InstrState → Prop} {a : α} {t : Prog α}
    (h : Path { s with onFault := E } a y t x) : Path s a y t x := by
  induction h with
  | ret => exact .ret
  | any le _ ih => exact .any le ih
  | choice ok _ ih => exact .choice ok ih
  | translate _ ih => exact .translate ih
  | fetch _ ih => exact .fetch ih
  | load _ ih => exact .load ih
  | store _ ih => exact .store ih
  | rmw _ ih => exact .rmw ih
  | fence _ ih => exact .fence ih
  | persist _ ih => exact .persist ih
  | changeTlb _ ih => exact .changeTlb ih
  | readMsr ok _ ih => exact .readMsr ok ih

theorem Ends.other {E : Exception → InstrState → Prop} {r x r' y}
    (h : Ends { s with onFault := E } W post r x r' y) : Ends s W post r x r' y :=
  have ⟨k, pc, ok, rel, rip⟩ := h.outcome
  ⟨h.saved, h.only, k, pc, ok, ⟨rel.gpr, rel.flags, rel.mem.low, rel.mem.read, rel.mem.write⟩, rip⟩

/-- States that agree do so whatever faults are accepted, if restarts are. -/
theorem At.accepting (h : At s late W p r₀ x₀ k r x) {E : Exception → InstrState → Prop}
    (restarts : ∀ e y, y.delayed = true → E e y) :
    At { s with onFault := E } (fun _ => True) W p r₀ x₀ k r x where
  ordinary := h.ordinary
  saved := h.saved
  only := h.only
  rel := ⟨h.rel.gpr, h.rel.flags, h.rel.mem.low, h.rel.mem.read, h.rel.mem.write⟩
  rip := h.rip
  setting := ⟨h.setting.apart, h.setting.plain, h.setting.calm, trivial, fun _ _ _ _ _ _ => restarts _ _ rfl⟩

/-- The same surroundings, where the only faults accepted are those that start the instruction again. -/
def restarting (s : WpEnv) : WpEnv := { s with onFault := fun _ y => y.delayed = true }

theorem strict_restarting : Strict (restarting s) := fun _ _ h => h

theorem At.restarting (h : At s late W p r₀ x₀ k r x) :
    At (restarting s) (fun _ => True) W p r₀ x₀ k r x := h.accepting fun _ _ => id

section
variable [Labels] {on : WpEnv → Prop} {pre : MachineData → Prop} {op : Operation w} {i : Instr}

/-- It is enough to show the converse where only restarts are accepted, and any flags may be left behind. -/
theorem Attains.intro (blind : ∀ s, on s → on (Agree.restarting s))
    (h : ∀ (s : WpEnv) (W : BitVec 64 → Prop) (k : MachineData) (r : Regs) (x : InstrState), on s → pre k →
      Strict s → At s (fun _ => True) W p r x k r x → x.delayed = false →
      Allows W (fun _ => True) (outcomes op p k) → ∀ m, Leaves (outcomes op p k) m →
      Can s i.dispatch r x fun _ r' y => Ends s W (· = m) r x r' y) : Attains on pre p op i := by
  intro s late W k r x here ok same calm says m left
  obtain ⟨a, r', y, path, calm, e⟩ :=
    h (Agree.restarting s) W k r x (blind s here) ok strict_restarting same.restarting calm says m left
  exact ⟨a, r', y, path.other, calm, e.other⟩

theorem Attains.weaken {on' : WpEnv → Prop} {pre' : MachineData → Prop} (h : Attains on pre p op i)
    (le : ∀ s, on' s → on s) (le' : ∀ k, pre' k → pre k) : Attains on' pre' p op i :=
  fun s late W k r x here ok => h s late W k r x (le s here) (le' k ok)

/-- **If Kraken's model leaves one outcome open, the converse follows from `Covers`.** -/
theorem CoversWhen.attains (cover : CoversWhen pre p op i) (one : ∀ k, Single (outcomes op p k)) :
    Attains on pre p op i := by
  intro s late W k r x _ ok same calm says m left
  have path := Can.of_runs strict_restarting calm (cover (Agree.restarting s) _ W (· = m) k r x ok
    same.restarting (fun _ _ => trivial) ((one k).allows says left))
  have ⟨a, r', y, path, calm, e⟩ := path
  exact ⟨a, r', y, path.other, calm, e.other⟩

end
end Agree
