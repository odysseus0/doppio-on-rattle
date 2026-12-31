module

public import Agree.Process.Step
public import Agree.Process.Linux
public import X86Demo.ProofInfra.Proofs.Adequate
public import Kraken.OmniSemantics

/-!
# A whole run of a process

Doppio proves `Eventually step Q p`: every run of its model from `p` comes to a state with `Q`. This
file turns that proof into a plan (`Tree`) that the one thread of a Linux process in Rattle's model
follows. `carried` is the result: if each step of Doppio's model is matched by one instruction cycle
or one system call of Rattle's model (`Moves`), then every run of the process is modelled at each
step and ends as `Q` says.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Sem X86.Insn
open Kraken.X64 (MachineData StatusFlags)

/-! ## A proof of `Eventually` as data -/

/-- The steps that a proof of `Eventually step Q p` goes through. -/
inductive Tree {π : Type} (step : π → (π → Prop) → Prop) (Q : π → Prop) : π → Type
  | done (p : π) (here : Q p) : Tree step Q p
  | step (p : π) (mid : π → Prop) (now : step p mid) (later : ∀ y, mid y → Tree step Q y) :
      Tree step Q p

section
variable {π : Type} {step : π → (π → Prop) → Prop} {Q : π → Prop}

theorem Tree.of_eventually {p : π} (h : Eventually step Q p) : Nonempty (Tree step Q p) := by
  induction h with
  | done p here => exact ⟨.done p here⟩
  | step p mid now _ ih => exact ⟨.step p mid now fun y m => Classical.choice (ih y m)⟩

/-- What the plan asks of the state in which it goes on. A page fault may leave other flags behind,
so this need not be the state `p`. -/
def Tree.Stands {p : π} : Tree step Q p → π → Prop
  | .done _ _, q => Q q
  | .step _ mid _ _, q => step q mid

theorem Tree.stands {p : π} : (t : Tree step Q p) → t.Stands p
  | .done _ here => here
  | .step _ _ now _ => now

/-- The plan goes on with an outcome of its first step. -/
inductive Tree.Next : (Σ p, Tree step Q p) → (Σ p, Tree step Q p) → Prop
  | mk {p : π} {mid : π → Prop} {now : step p mid} {later : ∀ y, mid y → Tree step Q y} {y : π}
      (m : mid y) : Next ⟨p, .step p mid now later⟩ ⟨y, later y m⟩

end

/-! ## The simulation -/

/-- What this file needs of a model like Doppio's: a state holds a machine state of Kraken, and
something else that instructions do not change. -/
structure Model (π : Type) where
  machine : π → Kraken.MachineState MachineData
  put : π → Kraken.MachineState MachineData → π
  machine_put : ∀ p m, machine (put p m) = m
  put_put : ∀ p m m', put (put p m) m' = put p m'
  step : π → (π → Prop) → Prop

/-- What is fixed during a run. -/
structure Setup (π ω : Type) where
  model : Model π
  subset : InstrSet
  config : UserConfig
  footprint : Footprint
  scope : Scope
  world : World interface ω
  goal : TraceSpec interface
  thread : Nat
  /-- The bytes that the program may write. -/
  own : BitVec 64 → Prop
  /-- The code: an address, and the bytes from there on. -/
  code : List (Nat × List Byte)
  /-- What the rest of a state of the model says of the kernel's state, of the memory and of what has
  happened. An instruction keeps it, as it changes only bytes that have an address. -/
  link : π → View interface State → Prop
  link_put : ∀ {p k v m}, link p v →
    (∀ a, (∀ kind la, v.kernel.space.lookup kind la ≠ some a) → m.get a = v.mem.get a) →
    link (model.put p k) { v with mem := m }

variable {π ω : Type} (S : Setup π ω)

/-- **The simulation relation**: the process is between two instructions, and agrees with the state
`p` of the model. -/
structure Here (p : π) (u : UserRegs) (v : View interface State) : Prop where
  plain : Plain u
  quiet : Quiet v.kernel S.thread
  apart : v.kernel.space.Apart
  gpr : ∀ r, u.gpr.get (gpr r) = (S.model.machine p).data.regs.get64 r
  flags : u.flags = flagsOf (S.model.machine p).data.status (S.model.machine p).data.df
  mem : ∀ s : WpEnv, s.space = v.kernel.space → s.footprint = S.footprint →
    MemRel s S.own (S.model.machine p).data.dmem v.mem
  rip : u.rip = (S.model.machine p).pc.toBitVec
  code : ∀ g ∈ S.code, PointsTo v.kernel.space S.footprint v.mem .execute g.1 g.2
  link : S.link p v

variable {S} in
theorem Here.rel {p : π} {u : UserRegs} {v : View interface State} (h : Here S p u v) (s : WpEnv)
    (space : s.space = v.kernel.space) (footprint : s.footprint = S.footprint) :
    Rel s S.own (S.model.machine p).data (intRegs u) v.mem :=
  ⟨h.gpr, h.flags, h.mem s space footprint⟩

/-- One step of the model from `p` is matched by one instruction, or by one system call. -/
inductive Moves (p : π) (mid : π → Prop) (u : UserRegs) (v : View interface State) : Prop
  | instruction {bytes : List Byte} {i : Instr} {next : U64} {left : Flags → Flags → Prop}
      (fetches : Fetches S.subset S.config S.footprint (intRegs u) v bytes i next)
      (lands : Lands S.own ⟨(S.model.machine p).pc, .ofBitVec next⟩ i left (S.model.machine p).data
        fun m => mid (S.model.put p m))
      (sameDf : ∀ old f, left old f → f.df = old.df)
      /- The instruction may start again with the flags that a page fault has left behind. -/
      (again : ∀ status : StatusFlags,
        left (flagsOf (S.model.machine p).data.status (S.model.machine p).data.df)
          (flagsOf status (S.model.machine p).data.df) →
        S.model.step (S.model.put p
          ⟨{ (S.model.machine p).data with status }, (S.model.machine p).pc⟩) mid)
  | call {bytes : List Byte} {next : U64}
      (fetches : Fetches S.subset S.config S.footprint (intRegs u) v bytes (.far .syscall) next)
      (stay : ∀ (w : UserRegs) (rcx r11 : U64), Plain w →
        intRegs w = { ((intRegs u).set .rcx rcx).set .r11 r11 with rip := next } →
        KernelProgWp S.footprint S.scope.linux S.world S.goal S.thread
          (fun w' v' => ∃ q, mid q ∧ Here S q w' v') (syscall .any S.scope S.thread w) [] v)

/-- The process is at an `exit_group` that `goal` accepts. -/
structure AtExit (u : UserRegs) (v : View interface State) : Prop where
  fetches : ∃ bytes next,
    Fetches S.subset S.config S.footprint (intRegs u) v bytes (.far .syscall) next
  number : u.gpr.get .rax = 231#64
  accepted : S.goal.post v.trace (.exited ((u.gpr.get .rdi).slice 0 8))

variable {S} {Q : π → Prop}

/-- The plan that the thread follows. -/
def plan (S : Setup π ω) (Q : π → Prop) : Spec interface State (Σ p, Tree S.model.step Q p) where
  Inv x u v := ∃ p, x.2.Stands p ∧ Here S p u v
  Next := Tree.Next

theorem Here.clobber {p : π} {u : UserRegs} {v : View interface State} (h : Here S p u v) (junk) :
    Here S p (clobber u junk) v :=
  ⟨{ h.plain with }, h.quiet, h.apart, h.gpr, h.flags, h.mem, h.rip, h.code, h.link⟩

theorem plan_ends : ∀ {p : π} (t : Tree S.model.step Q p), (plan S Q).Ends ⟨p, t⟩
  | _, .done _ _ => .step nofun
  | _, .step _ _ _ later => .step fun _ next => by
      cases next with | mk m => exact plan_ends (later _ m)

/-! ## The plan is followed -/

variable {S : Setup π ω} {Q : π → Prop} {x : Σ p, Tree S.model.step Q p}

theorem after_resumed {delayed : Bool} {u : UserRegs} {v : View interface State}
    (h : (plan S Q).After x delayed u v) : Resumed ((plan S Q).After x delayed) u v := by
  intro junk
  rcases h with ⟨y, next, p, stands, here⟩ | ⟨late, p, stands, here⟩
  · exact .inl ⟨y, next, p, stands, here.clobber junk⟩
  · exact .inr ⟨late, p, stands, here.clobber junk⟩

/-- A state with other status flags. -/
theorem Here.withFlags {p : π} {u : UserRegs} {v : View interface State} (h : Here S p u v)
    {f : Flags} (df : f.df = (intRegs u).flags.df) :
    ∃ status, f = flagsOf status (S.model.machine p).data.df ∧
      Here S (S.model.put p ⟨{ (S.model.machine p).data with status }, (S.model.machine p).pc⟩)
        { u with flags := f } v := by
  have same : f.df = (S.model.machine p).data.df :=
    df.trans (congrArg Flags.df h.flags)
  have e : f = flagsOf ⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩ (S.model.machine p).data.df := by
    rw [← same]; rfl
  refine ⟨_, e, { h.plain with }, h.quiet, h.apart, ?_, ?_, ?_, ?_, h.code,
    S.link_put h.link fun _ _ => rfl⟩ <;> rw [S.model.machine_put]
  · exact h.gpr
  · exact e
  · exact h.mem
  · exact h.rip

/-- What a cycle of the thread is proved in: the thread is at `x` in the plan, and a fault goes to the kernel. -/
abbrev env (S : Setup π ω) (Q : π → Prop) (x : Σ p, Tree S.model.step Q p) (r : Regs) (v : View interface State)
    (j : Fin (S.config.lastCore + 1)) : WpEnv :=
  ⟨S.config, v.kernel.space, S.footprint,
    (plan S Q).Raised S.footprint S.scope.linux S.world S.goal S.thread x v, S.config.cfg.cpu j, r⟩

/-- One cycle of the thread at `x` takes it on in the plan. -/
abbrev Cycles (S : Setup π ω) (Q : π → Prop) (x : Σ p, Tree S.model.step Q p) (r : Regs) (v : View interface State)
    (j : Fin (S.config.lastCore + 1)) : Prop :=
  (env S Q x r v j).Wp ((cycleWithin S.subset).run (S.config.cfg.cpu j) r) ⟨r, v.mem, false⟩
    ((plan S Q).Done S.footprint S.scope.linux S.world S.goal S.thread x v)

variable {p p₀ : π} {r : Regs} {v : View interface State} {j : Fin (S.config.lastCore + 1)}

/-- **A page fault starts the instruction again**, with the flags `f`. -/
theorem Here.restarts {f : Flags} (stands : x.2.Stands p) (here : Here S p { r.user with flags := f } v) (la acc cause)
    (found : (v.kernel.space.lookup acc.kind la.toNat).isSome) :
    (env S Q x r v j).onFault (.pageFault la acc cause) ⟨{ r with flags := f }, v.mem, true⟩ :=
  paging_wp rfl (here.quiet.pageFault found (after_resumed (.inr ⟨rfl, p, stands, here⟩)))

/-- **A cycle at a `syscall`**: the rest is a proof about the kernel's code. -/
theorem cycles_call (stands : x.2.Stands p) (here : Here S p r.user v) (o : Ordinary S.config r) {bytes next}
    (fetches : Fetches S.subset S.config S.footprint (intRegs r.user) v bytes (.far .syscall) next)
    (stay : ∀ (w : UserRegs) (rcx r11 : U64), Plain w →
      intRegs w = { ((intRegs r.user).set .rcx rcx).set .r11 r11 with rip := next } →
      KernelProgWp S.footprint S.scope.linux S.world S.goal S.thread ((plan S Q).After x false)
        (syscall .any S.scope S.thread w) [] v) : Cycles S Q x r v j := by
  cases fetches.next
  refine WpEnv.Wp.cycle (s := env S Q x r v j) (fetches.inSubset _ o rfl) rfl o rfl fetches.low fetches.code
    (fetches.decodes j) (fun la acc cause => here.restarts stands la acc cause)
    (runs_systemCall (o.fetched _) fun _ _ _ => ⟨masked_tf _ here.plain.noStep, called o, ?_⟩)
  exact paging_wp rfl (stay _ _ _ { here.plain with } rfl)

/-- **A cycle at any other instruction** ends in a state that the step of the model allows. -/
theorem cycles_instruction (valid : S.footprint.Valid) {mid : π → Prop} {now : S.model.step p₀ mid}
    {later : ∀ y, mid y → Tree S.model.step Q y} (stands : S.model.step p mid) (here : Here S p r.user v)
    (o : Ordinary S.config r) {bytes : List Byte} {i : Instr} {next : U64} {left : Flags → Flags → Prop}
    (fetches : Fetches S.subset S.config S.footprint (intRegs r.user) v bytes i next)
    (lands : Lands S.own ⟨(S.model.machine p).pc, .ofBitVec next⟩ i left (S.model.machine p).data
      fun m => mid (S.model.put p m))
    (sameDf : ∀ old f, left old f → f.df = old.df)
    (again : ∀ status : StatusFlags,
      left (flagsOf (S.model.machine p).data.status (S.model.machine p).data.df)
        (flagsOf status (S.model.machine p).data.df) →
      S.model.step (S.model.put p ⟨{ (S.model.machine p).data with status }, (S.model.machine p).pc⟩) mid) :
    Cycles S Q ⟨p₀, .step p₀ mid now later⟩ r v j := by
  let s := env S Q ⟨p₀, .step p₀ mid now later⟩ r v j
  have rel := here.rel s rfl rfl
  /- The instruction writes only bytes that have an address. -/
  let s' : WpEnv := { s with footprint := mapped v.kernel.space S.footprint }
  have rel' : Rel s' S.own (S.model.machine p).data (intRegs r.user) v.mem :=
    ⟨rel.gpr, rel.flags, rel.mem.low, rel.mem.read, fun la there own =>
      have ⟨a, found, found', writable⟩ := rel.mem.write la there own
      ⟨a, found, found', writable, _, _, found⟩⟩
  have code : PointsTo s'.space s'.footprint v.mem .execute r.rip.toNat bytes :=
    ⟨fetches.code.byte⟩
  refine WpEnv.Wp.mono (s := s) (Wp.widen (f := S.footprint) (space' := v.kernel.space)
    (Wp.kept (m₀ := v.mem) (cycle_lands (s := s') lands rfl o here.apart
    (fetches.inSubset _ o rfl) fetches.low code (fetches.decodes j) rel' ?_ ?_) .refl)) ?_
  · exact fetches.next
  · intro f la acc cause possible found
    rcases possible with rfl | possible
    · exact here.restarts (x := ⟨p₀, .step p₀ mid now later⟩) (j := j) stands la acc cause found
    have ⟨status, e, here'⟩ := here.withFlags (sameDf _ _ possible)
    exact here'.restarts (x := ⟨p₀, .step p₀ mid now later⟩) (j := j) (again status (rel.flags ▸ e ▸ possible))
      la acc cause found
  rintro r' y ⟨⟨saved, only, k', pc', m, rel', rip⟩, kept⟩
  generalize intRegs r'.user = b at only rel'
  subst only
  have user : (withIntRegs { r with user := fetched r.user bytes.length } b).inUserMode =
    true := (o.fetched bytes.length).inUser
  rw [Spec.Done, user, saved]
  refine ⟨⟨rfl, ⟨o.hidden, restoreKept_same _⟩, ⟨rfl, rfl, here.plain.data⟩, ⟨rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩⟩, .inl ⟨_, .mk m, _, (later _ m).stands, ?_⟩⟩
  refine ⟨⟨here.plain.code, here.plain.noStep, here.plain.noAlignment, here.plain.keys,
    here.plain.data, here.plain.base⟩, here.quiet, here.apart, ?_, ?_, fun s' space footprint => ?_,
    ?_, fun g member => ?_, S.link_put here.link fun a free => ?_⟩
  · rw [S.model.machine_put]
    exact rel'.gpr
  · rw [S.model.machine_put]
    exact rel'.flags
  · rw [S.model.machine_put]
    refine ⟨rel'.mem.low, by rw [space, footprint]; exact rel'.mem.read,
      fun la there own => ?_⟩
    rw [space, footprint]
    have ⟨a, found, found', writable⟩ := rel'.mem.write la there own
    exact ⟨a, found, found', writable.1⟩
  · rw [S.model.machine_put]
    exact rip
  · exact (here.code g member).congr fun _ a _ _ allowed =>
      kept a fun writable => (valid a allowed).2 writable.1
  · exact kept a fun ⟨_, kind, la, found⟩ => free kind la found

/-- **The thread follows the plan**: one cycle for each step of the model, or one more try after a page fault. -/
theorem follows (valid : S.footprint.Valid) (quiet : S.world.Passive)
    (moves : ∀ p mid u v, S.model.step p mid → Here S p u v → Moves S p mid u v)
    (ends : ∀ p u v, Q p → Here S p u v → AtExit S u v) :
    Refines (isaWithin S.subset) S.config S.footprint S.scope.linux S.world S.goal S.thread
      (plan S Q) where
  valid := valid
  quiet := quiet
  answers := answerExists
  calm _ _ _ now := now.elim fun _ h => h.2.quiet.calm
  current _ _ _ now := now.elim fun _ h => switchTo_alone h.2.quiet.stores.2
  interrupt x u v now := by
    have ⟨p, stands, here⟩ := now
    exact paging_wp rfl (here.quiet.interrupt (after_resumed (.inr ⟨rfl, p, stands, here⟩)))
  instruction x r v j now mode settled := by
    rw [isaWithin_plain mode.1.runsPlainly]
    obtain ⟨p, stands, here⟩ := now
    have o : Ordinary S.config r := ⟨here.plain, mode.1, settled⟩
    obtain ⟨p₀, t⟩ := x
    cases t with
    | done _ _ =>
      have ⟨⟨_, _, fetches⟩, number, accepted⟩ := ends p _ v stands here
      refine cycles_call stands here o fetches fun w rcx r11 _ entry => here.quiet.exit ?_ ?_
      all_goals
        have gpr : w.gpr = ((r.user.gpr.set .rcx rcx).set .r11 r11) := congrArg IntRegs.gpr entry
        rw [gpr]
      · exact number
      · exact accepted
    | step _ mid now later =>
      cases moves p mid _ v stands here with
      | call fetches stay =>
        refine cycles_call stands here o fetches fun w rcx r11 plain entry => ?_
        refine kernelProgWp_mono ?_ (stay w rcx r11 plain entry)
        rintro _ _ ⟨q, m, here⟩
        exact .inl ⟨_, .mk m, q, (later q m).stands, here⟩
      | instruction fetches lands sameDf again =>
        exact cycles_instruction valid stands here o fetches lands sameDf again

/-- **A proof about Doppio's model holds of the process in Rattle's model of Linux.** Suppose every
run of the model from `p` comes to a state with `Q`, each step of the model is matched by an
instruction or a system call (`moves`), and a state with `Q` is an `exit_group` that `goal` accepts
(`ends`). Then a one-thread process that agrees with `p` is modelled at every step of every run,
ends only as `goal` accepts, and does end if `goal` does not let it wait. -/
theorem carried {p : π} {c : Closed interface State ω} {u : UserRegs}
    (proved : Eventually S.model.step Q p)
    (valid : S.footprint.Valid) (quiet : S.world.Passive)
    (moves : ∀ p mid u v, S.model.step p mid → Here S p u v → Moves S p mid u v)
    (ends : ∀ p u v, Q p → Here S p u v → AtExit S u v)
    {v : View interface State} (alone : Alone S.footprint c S.thread v)
    (ready : c.threads.get S.thread = .ready u) (here : Here S p u v)
    (allowed : S.goal.allowed v.trace) (reached : S.world.Reachable c.trace c.world) :
    Always (isaWithin S.subset) S.config S.scope.linux S.world c (fun _ => S.goal.allowed) ∧
      Partial (isaWithin S.subset) S.config S.scope.linux S.world c (fun _ => S.goal.post) ∧
      (¬ S.goal.mayWait →
        Total (isaWithin S.subset) S.config S.scope.linux S.world c fun _ => S.goal.post) := by
  have ⟨t⟩ := Tree.of_eventually proved
  have ⟨always, partially, total⟩ := adequate _ _ _ _ _ _ _ _ _ _ _ c S.thread ⟨p, t⟩ u v
    (follows valid quiet moves ends) alone ready ⟨p, t.stands, here⟩ allowed reached
  exact ⟨always, partially, fun eager => total eager (plan_ends t)⟩

end Agree
