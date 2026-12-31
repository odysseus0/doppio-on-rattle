module

public import Agree.Process.Reply

/-!
# From the program into a system call, and back

A proof of `Answers … c` has three parts: `call_wp` goes from the `syscall` instruction to Rattle's `doSyscall`; the
proof about the call itself; and `finish_wp` with `Here.back` or `Here.same` goes back to the program. For the calls
that ask the world, `Honest.exchange` turns the assumptions about the world into an `Exchange`
(`Agree/Process/Reply.lean`).
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel)

/-! ## Into the call -/

section
variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {S : Scope}

/-- The calls of Doppio's contract, as Rattle names them. -/
def linuxCall : OsCall → Sysno
  | .openat => .openat
  | .read => .read
  | .mmap => .mmap
  | .madvise => .madvise
  | .write => .write
  | .exit => .exit_group

/-- **From the `syscall` instruction to the call itself.** -/
theorem call_wp {c : OsCall} (other : c ≠ .exit) {rax : UInt64} (number : rax.toNat = sysNumber c)
    (held : u.gpr.get .rax = rax.toBitVec)
    (passes : ∀ c ∈ doppioCalls, (v.kernel.task i).seccomp.Passes c)
    (rest : KernelProgWp f S.linux W goal i Q
      ((toWord (doSyscall .any S i u (linuxCall c))).bind (syscallReturn i u)) [] v) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  have rax : u.gpr.get .rax = BitVec.ofNat 64 (sysNumber c) := by
    rw [held, ← number]
    exact BitVec.eq_of_toNat_eq (by simp)
  have passes := passes (linuxCall c) (by
    cases c <;> first | exact absurd rfl other | simp [linuxCall, doppioCalls])
  cases c <;> first | exact absurd rfl other | skip
  all_goals
    refine systemCall_wp rax passes rfl ?_
    rw [dispatch, callNumber, rax]
    exact rest
end

/-! ## Back to the program -/

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {v : View interface State}
universe w

/-- A process with the invariant can take the way back from a call. -/
theorem Linked.ready (l : Linked B input v) (q : Quiet v.kernel B.thread) :
    Ready v.kernel B.thread := { q with noHandlers := l.noHandlers, unwoken := l.unwoken }

/-- Signals that are held back do not matter. -/
theorem Linked.holding (l : Linked B input v) (pending : List SigInfo) :
    Linked B input (holding v pending) := { l with }

/-- An event that opens no file and delivers no bytes. -/
theorem Linked.noted {e : Event interface} (l : Linked B input v) (opens : opening e = none)
    (gives : ∀ o, delivered o e = none) : Linked B input (v.note e) :=
  { l with record := l.record.quiet opens gives }

/-- The code stays: no call changes a byte of a frame that was in use at the start. -/
theorem Linked.code {v' : View interface State} {input' : Option Input} (l : Linked B input v)
    (l' : Linked B input' v') (apart : v.kernel.space.Apart)
    (same : ∀ a, a < B.frames * pageBytes → v'.mem.get a = v.mem.get a) {la : Nat} {bytes : List Byte}
    (held : PointsTo v.kernel.space (rights B.pages.space) v.mem .execute la bytes) :
    PointsTo v'.kernel.space (rights B.pages.space) v'.mem .execute la bytes := by
  refine ⟨fun k b at_k => ?_⟩
  obtain ⟨a, found, value, code⟩ := held.byte k b at_k
  have ⟨⟨la', first⟩, _⟩ := code
  have ⟨now, low⟩ := l.still first
  cases apart _ _ _ _ _ found now
  exact ⟨a, (l'.still first).1, (same a low).trans value, code⟩

variable {args : List (List UInt8)} {waits : Prop} {code : List (Nat × List Byte)}
  {subset : InstrSet} {config : UserConfig} {scope : Scope} {W : World interface ω} {side : Side}
  {p : Proc} {u : UserRegs} {next : Int64} {mid : Proc → Prop}

/-- The registers at the entry of the kernel: SYSCALL changes only RCX and R11. -/
theorem Here.reg {π ω : Type} {S : Setup π ω} {p : π} {u w : UserRegs} {v : View interface State}
    {rcx r11 rip : U64} (here : Here S p u v)
    (entry : intRegs w = { ((intRegs u).set .rcx rcx).set .r11 r11 with rip := rip })
    (r : Kraken.X64.Reg64) (h : Agree.gpr r ≠ .rcx := by exact nofun)
    (h' : Agree.gpr r ≠ .r11 := by exact nofun) :
    w.gpr.get (Agree.gpr r) = (S.model.machine p).data.regs.get64 r := by
  have regs : w.gpr = (u.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  rw [regs, Table.get_set', ite_eq_right h', Table.get_set', ite_eq_right h]
  exact here.gpr r

/-- The number of a call and its arguments, as the kernel finds them. -/
structure Arguments (p : Proc) (w : UserRegs) : Prop where
  rax : w.gpr.get .rax = p.m.data.regs.rax.toBitVec
  rdi : w.gpr.get .rdi = p.m.data.regs.rdi.toBitVec
  rsi : w.gpr.get .rsi = p.m.data.regs.rsi.toBitVec
  rdx : w.gpr.get .rdx = p.m.data.regs.rdx.toBitVec
  r10 : w.gpr.get .r10 = p.m.data.regs.r10.toBitVec
  r9 : w.gpr.get .r9 = p.m.data.regs.r9.toBitVec

theorem Here.arguments
    (here : Here ((surroundings.{w} B args waits code subset config scope W).setup f args p0 side) p u v)
    {w : UserRegs} {rcx r11 rip : U64}
    (entry : intRegs w = { ((intRegs u).set .rcx rcx).set .r11 r11 with rip := rip }) : Arguments p w :=
  ⟨here.reg entry .rax, here.reg entry .rdi, here.reg entry .rsi, here.reg entry .rdx, here.reg entry .r10,
    here.reg entry .r9⟩

/-- The memory of Doppio's model and the kernel's, with no instruction at hand. -/
theorem Here.memory {π ω : Type} {S : Setup π ω} {p : π} {u : UserRegs} {v : View interface State}
    (here : Here S p u v) : ∃ s : WpEnv, s.space = v.kernel.space ∧ s.footprint = S.footprint ∧
      MemRel s S.own (S.model.machine p).data.dmem v.mem :=
  let s : WpEnv := ⟨S.config, v.kernel.space, S.footprint, fun _ _ => True,
    ⟨S.config.cfg.cpu 0, ⟨u, S.config.systemRegs 0, .initial⟩⟩⟩
  ⟨s, rfl, rfl, here.mem s rfl rfl⟩

/-- A byte of Doppio's memory is in user memory and can be read. -/
theorem Here.held {π ω : Type} {S : Setup π ω} {p : π} {u : UserRegs} {v : View interface State}
    (here : Here S p u v) {x : BitVec 64} (there : x ∈ (S.model.machine p).data.dmem) :
    x.toNat < 2 ^ 47 ∧ ∃ a, v.kernel.space.lookup .read x.toNat = some a := by
  have ⟨s, space, _, rel⟩ := here.memory
  have ⟨b, value⟩ := Option.isSome_iff_exists.1 (Std.ExtHashMap.mem_iff_isSome_getElem?.1 there)
  have ⟨a, found, _⟩ := rel.read x b value
  exact ⟨rel.low x there, a, space ▸ found⟩

/-- A range of bytes below 2 ^ 47 does not wrap. -/
theorem no_wrap {a : BitVec 64} {n : Nat}
    (low : ∀ k < n, (a + BitVec.ofNat 64 k).toNat < 2 ^ 47) :
    ∀ k < n, (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro small
    have before := ih (by omega)
    have := low k (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega

/-- What Doppio's contract asks of an outcome: registers that a call destroys may hold anything. -/
abbrev Outcome (p : Proc) (next : Int64) (mid : Proc → Prop) (answer : BitVec 64) (memory : DataMem)
    (input : Option Input) : Prop :=
  ∀ (rcx r11 : UInt64) (flags : StatusFlags) (vectors : Kraken.X64.RegZmms),
    mid ⟨⟨{ regs := { p.m.data.regs with rax := UInt64.ofBitVec answer, rcx := rcx, r11 := r11 },
            zmms := vectors, status := flags, df := p.m.data.df, dmem := memory }, next⟩, input⟩

/-- **Back to `Here`.** The registers and the code are dealt with. What is left for each call is the
outcome in Doppio's contract, the memory of the outcome, and the invariant. -/
theorem Here.back
    (here : Here ((surroundings.{w} B args waits code subset config scope W).setup f args p0 side) p u v)
    {w : UserRegs} {rcx r11 : U64} (plain : Plain w)
    (entry : intRegs w = { ((intRegs u).set .rcx rcx).set .r11 r11 with rip := next.toBitVec })
    {v' : View interface State} {answer : BitVec 64} {memory : DataMem} {input : Option Input}
    (outcome : Outcome p next mid answer memory input)
    (quiet : Quiet v'.kernel B.thread) (apart : v'.kernel.space.Apart)
    (mem : ∀ s : WpEnv, s.space = v'.kernel.space → s.footprint = rights B.pages.space →
      MemRel s (fun x => Writable p0 x.toNat) memory v'.mem)
    (same : ∀ a, a < B.frames * pageBytes → v'.mem.get a = v.mem.get a)
    (link : Linked B input v') :
    Resumed (fun w' v' => ∃ q, mid q ∧
      Here ((surroundings.{w} B args waits code subset config scope W).setup f args p0 side) q w' v')
      (returned w answer) v' := by
  intro junk
  have regs : w.gpr = (u.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  have flags : w.flags = u.flags := congrArg IntRegs.flags entry
  have rip : w.rip = next.toBitVec := congrArg IntRegs.rip entry
  refine ⟨_, outcome (.ofBitVec rcx) (.ofBitVec r11) p.m.data.status p.m.data.zmms, ?_⟩
  refine Here.clobber (S := (surroundings.{w} B args waits code subset config scope W).setup f args p0 side)
    (u := returned w answer) (Here.mk { plain with } quiet apart ?_ ?flags ?mem ?rip ?_ ?link) junk
  case link => exact link
  case flags => exact flags.trans here.flags
  case rip => exact rip
  case mem => exact mem
  · intro r
    have old := here.gpr r
    show ((w.gpr.set .rax answer).get (Agree.gpr r)) = _
    rw [regs]
    cases r <;> simp only [Agree.gpr, Table.get_set', reduceCtorEq, ite_true, ite_false] <;>
      first | exact old | rfl
  · exact fun g member => here.link.code link here.apart same (here.code g member)

/-- **Back to `Here`** after a call that changed neither pages nor memory. -/
theorem Here.same
    (here : Here ((surroundings.{w} B args waits code subset config scope W).setup f args p0 side) p u v)
    {w : UserRegs} {rcx r11 : U64} (plain : Plain w)
    (entry : intRegs w = { ((intRegs u).set .rcx rcx).set .r11 r11 with rip := next.toBitVec })
    {v' : View interface State} {answer : BitVec 64} {input : Option Input}
    (outcome : Outcome p next mid answer p.m.data.dmem input)
    (quiet : Quiet v'.kernel B.thread) (pages : v'.kernel.pages = v.kernel.pages)
    (memory : v'.mem = v.mem) (link : Linked B input v') :
    Resumed (fun w' v' => ∃ q, mid q ∧
      Here ((surroundings.{w} B args waits code subset config scope W).setup f args p0 side) q w' v')
      (returned w answer) v' := by
  have space : v'.kernel.space = v.kernel.space := congrArg PageMap.space pages
  exact here.back plain entry outcome quiet (space ▸ here.apart)
    (fun s same rights => memory ▸ here.mem s (same.trans space) rights) (fun _ _ => memory ▸ rfl) link

/-! ## A question to the world -/

/-- **`Honest` as an `Exchange`.** What is left for a call: Rattle's test of a reply passes what is
`Shaped`, and `P` follows from what the test passes. -/
theorem Honest.exchange {thread : Nat} {descriptors : List Nat} (honest : Honest W thread descriptors waits)
    {q : Request} (asks : Asks q) {Fits : q.Reply → Prop}
    {P : q.Reply → View interface State → Prop}
    (shaped : ∀ a, Shaped descriptors q a → Fits a)
    (after : ∀ a, Fits a → P a (answered v thread q a)) :
    Exchange W (goal.{w} args waits) thread q Fits v P where
  asked := trivial
  due _ reached := honest.covers _ _ _ reached asks
  offered _ reached due :=
    have ⟨a, w', shape, replies⟩ := honest.offers _ _ _ reached asks due
    ⟨a, shaped a shape, w', replies⟩
  answered a fits _ := ⟨trivial, after a fits⟩

/-- **A request that changes the state**, such as `openat` and `read` make: the request changes the state by `g`,
and `admit` tests the reply and changes the state again. It must admit each reply that is `Shaped`. -/
theorem Honest.ask_wp {thread : Nat} {descriptors : List Nat} (honest : Honest W thread descriptors waits)
    {rights : Footprint} {Q : UserRegs → View interface State → Prop} {pins : List Pin}
    {q : Request} (asks : Asks q) {g : State → State} {admit : q.Reply → State → Option State}
    {ready : State → Bool} {k : Option q.Reply → M UserRegs}
    (keeps : v.Keeps scope.linux thread { v with kernel := g v.kernel } pins)
    (calm : ready (g v.kernel) = false)
    (shaped : ∀ a, Shaped descriptors q a → ∃ x, admit a (g v.kernel) = some x)
    (kept : ∀ a x, admit a (g v.kernel) = some x →
      View.Keeps scope.linux thread { v with kernel := g v.kernel } { v with kernel := x } pins)
    (rest : ∀ a x, admit a (g v.kernel) = some x →
      KernelProgWp rights scope.linux W (goal.{w} args waits) thread Q (k (some a)) pins
        { answered v thread q a with kernel := x }) :
    KernelProgWp rights scope.linux W (goal.{w} args waits) thread Q
      (.ask (.send q g) fun _ => .ask (.receive q admit ready) k) pins v := by
  refine ⟨⟨trivial, keeps⟩, calm, fun w reached => ⟨honest.covers _ _ _ reached asks, fun due => ?_,
    fun a x _ fits _ => ⟨⟨trivial, kept a x fits⟩, rest a x fits⟩⟩⟩
  have ⟨a, w', shape, replies⟩ := honest.offers _ _ _ reached asks due
  have ⟨x, fits⟩ := shaped a shape
  exact ⟨a, x, w', fits, replies⟩

end

end Agree
