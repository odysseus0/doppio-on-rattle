-- The lemmas under "From Rattle's proof of its demo" are Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import Agree.ProcessKernel
public import X86User.Exec.SystemRegs

/-!
# Rules for one system call

A proof of `Answers … c` has three parts: `call_wp` goes from the `syscall` entry to Rattle's
`doSyscall`; the proof about the call itself; and `finish_wp` with `Here.back` or `Here.same` goes
back to the program. For the calls that ask the world, `Honest.exchange` turns the assumptions about
the world into Rattle's `Exchange`, `handOver_wp` sends the request, and `incur_wp` deals with a
signal that the reply brings.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel)

/-! ## From Rattle's proof of its demo -/

theorem bind_assoc' {κ α β γ : Type} (g : α → KernelProg interface κ β)
    (k : β → KernelProg interface κ γ) : (m : KernelProg interface κ α) →
    (m.bind g).bind k = m.bind fun a => (g a).bind k
  | .ret _ | .exit _ => rfl
  | .ask q rest => congrArg (KernelProg.ask q) (funext fun a => bind_assoc' g k (rest a))

section
variable {κ ω : Type} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {f : Footprint}

def asked (v : View interface κ) (i : Nat) (q : Request) : View interface κ :=
  v.note (.request i q)

def answered (v : View interface κ) (i : Nat) (q : Request) (a : q.Reply) : View interface κ :=
  (asked v i q).note (.reply i q a)

variable (W goal i) in
/-- It is right to ask `q`, and `P` follows each reply that fits. -/
structure Exchange (q : Request) (Fits : q.Reply → Prop) (v : View interface κ)
    (P : q.Reply → View interface κ → Prop) : Prop where
  asked : goal.allowed (asked v i q).trace
  due : ∀ w, W.Reachable (Agree.asked v i q).trace w →
    W.describes w i q = true ∧ (goal.mayWait ∨ W.willReply w i q = true)
  offered : ∀ w, W.Reachable (Agree.asked v i q).trace w → W.willReply w i q = true →
    ∃ a, Fits a ∧ ∃ w', W.Replies w i q a w'
  answered : ∀ a, Fits a →
    (∃ w w', W.Reachable (Agree.asked v i q).trace w ∧ W.Replies w i q a w') →
    goal.allowed (answered v i q a).trace ∧ P a (answered v i q a)

theorem admitIf_some {α : Type} {fits : α → Bool} {a} {x y : κ} :
    admitIf fits a x = some y ↔ fits a = true ∧ x = y := by
  simp [admitIf]
end

section
variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {pins : List Pin} {S : Scope}

/-- A `Quiet` process that handles no signal and was not woken for one: what the way back from a
call needs, and what raising a signal needs. -/
structure Ready (x : State) (i : Nat) : Prop extends Quiet x i where
  noHandlers : ∀ number, x.disposition number ≠ .handle
  unwoken : x.spuriouslyWoken = []

theorem Ready.single {x : State} (r : Ready x i) : x.tasks.length = 1 := by rw [r.own]; rfl

theorem Ready.singleThreaded {x : State} (r : Ready x i) : x.singleThreaded = true := by
  simp [State.singleThreaded, r.single, (Bool.and_eq_true_iff.1 r.stores.2).1]

theorem Ready.nothing {x : State} (r : Ready x i) : x.pending.filter
    (fun g => isFor (x.task i).tid g && sigismember (x.unblocked i) g.signo) = [] :=
  List.filter_eq_nil_iff.2 fun g held => by simp [State.unblocked, inSet_not (r.held g held)]

theorem Ready.idle {x : State} (r : Ready x i) : x.mustDeliver i = false :=
  Bool.or_eq_false_iff.2 ⟨r.going,
    List.any_eq_false.2 fun g held => by simp [State.unblocked, inSet_not (r.held g held)]⟩

/-- **The way back**: the result is in RAX, and the program goes on. -/
theorem finish_wp {result} (r : Ready v.kernel i) (granted : v.Intact S.linux pins)
    (post : Resumed Q (returned u result) v) :
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins v := by
  refine get_wp granted ?_
  simp only [exitOrDeliver, refreshRseq, r.noSequences, r.uncut, r.idle, r.unwoken, r.calm]
  exact r.resume granted post

/-! ### Failures as results -/

theorem toWord_ofWord {result} : toWord (ofWord result) = .ret result := by
  rw [ofWord]
  split
  · exact congrArg KernelProg.ret (by simp [negErrno, errnoOf, -BitVec.toNat_neg])
  · rfl

/-- A word that is turned into a failure and back is returned as it was. -/
theorem toWord_wp {k : U64 → M UserRegs} : {m : M U64} → ∀ {pins v},
    KernelProgWp f S.linux W goal i Q (m.bind k) pins v →
    KernelProgWp f S.linux W goal i Q ((toWord (m.bind ofWord)).bind k) pins v
  | .ret _, _, _, w => by rw [KernelProg.bind, toWord_ofWord]; exact w
  | .exit (.fail _), _, _, w => w.elim
  | .exit (.thread _), _, _, w | .exit .unmodelled, _, _, w => w
  | .ask _ _, _, _, w => kernelWp_mono w fun _ _ => toWord_wp

/-! ### A request and its reply -/

theorem Exchange.wp {q : Request} {Fits : q.Reply → Prop} {fits : q.Reply → Bool}
    {k : Option q.Reply → KernelProg interface State UserRegs} {P : q.Reply → View interface State → Prop}
    {ready : State → Bool} (x : Exchange W goal i q Fits v P) (waits : ready v.kernel = false)
    (granted : v.Intact S.linux pins) (tests : ∀ a, fits a = true ↔ Fits a)
    (rest : ∀ a, Fits a → P a (Agree.answered v i q a) →
      KernelProgWp f S.linux W goal i Q (k (some a)) pins (Agree.answered v i q a)) :
    KernelProgWp f S.linux W goal i Q
      (.ask (.send q fun x => x) fun _ => .ask (.receive q (admitIf fits) ready) k) pins v := by
  refine ⟨⟨x.asked, granted, id⟩, waits, fun w after =>
    ⟨x.due w after, fun due => ?_, fun a _ _ fitting replies => ?_⟩⟩
  · have ⟨a, fitting, _, replies⟩ := x.offered w after due
    exact ⟨a, _, _, admitIf_some.2 ⟨(tests a).2 fitting, rfl⟩, replies⟩
  · obtain ⟨ok, rfl⟩ := admitIf_some.1 fitting
    have fitting := (tests a).1 ok
    exact (x.answered a fitting ⟨_, _, after, replies⟩).imp (⟨·, granted, id⟩) (rest a fitting)

theorem grants_one {kind : AccessKind} {start : U64} {bytes : List Byte}
    (h : PointsTo v.kernel.space f v.mem kind start.toNat bytes) :
    v.Grants S.linux [⟨start, bytes.length, kind⟩] :=
  (Bool.and_true _).trans h.granted

theorem borrow_wp {start : U64} {bytes : List Byte} {k : List Byte → M UserRegs}
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (rest : KernelProgWp f S.linux W goal i Q (k bytes)
      ({ Buffer.pin ⟨start, bytes.length, .read⟩ v.kernel.space with loose := true } :: pins) v) :
    KernelProgWp f S.linux W goal i Q (.ask (.pinLoose ⟨start, bytes.length, .read⟩) k) pins v := by
  refine ⟨grants_one buffer, fun seen same => ?_⟩
  rw [View.loc, Buffer.loc_eq]
  exact (buffer.seen same).symm ▸ rest

theorem refuses_held {kind} {start : U64} {bytes : List Byte}
    (h : PointsTo v.kernel.space f v.mem kind start.toNat bytes) :
    v.kernel.bufferMustFault ⟨start, bytes.length, kind⟩ = false := by
  cases bytes with
  | nil => rfl
  | cons =>
    have ⟨_, found, _⟩ := h.head
    simp [MmState.bufferMustFault, MmState.mustFault,
      show v.kernel.pages.space.lookup _ _ = _ from found]

/-- A lone thread sends its request at once. The reply is in the trace, and the state, but for what
`k` does with the reply, is as it was. -/
theorem handOver_wp {c : Signature} {allowed : U64 → Bool} {lent : List Marshalled}
    {k : SyscallReply → M UserRegs} {Fits P}
    (r : Ready v.kernel i) (granted : v.Intact S.linux pins)
    (slow : c.result.interruptible = true)
    (x : Exchange W goal i (.syscall c.call (lent.map (·.arg)) false) Fits v P)
    (tests : ∀ a, wellFormedReply allowed lent a = true ↔ Fits a)
    (rest : ∀ a after, Fits a → after.kernel = v.kernel → after.mem = v.mem → P a after →
      KernelProgWp f S.linux W goal i Q ((unmarshal lent unmodelled (some a)).bind k) pins after) :
    KernelProgWp f S.linux W goal i Q ((drainThenSend i c allowed lent).bind k) pins v := by
  refine get_wp granted ?_
  simp only [KernelProg.bind, r.singleThreaded, r.stores.1, sendAndReceive, slow,
    Bool.not_false, Bool.and_true, ↓reduceIte]
  refine change_wp (if_pos (beq_iff_eq.2 r.single)) ⟨granted, id⟩ ?_
  simp only [KernelProg.bind, r.uncut]
  exact x.wp r.calm granted tests fun a fitting => rest a _ fitting rfl rfl

/-! ### A signal that the reply brings -/

def holding (v : View interface State) (pending : List SigInfo) : View interface State :=
  { v with kernel.pending := pending }

/-- The thread has a signal of its own to take, which kills. -/
structure Doomed (x : State) (i : Nat) (g : SigInfo) : Prop where
  own : g.target = (x.task i).tid ∧ g.processDirected = false
  untimed : timerOf g = none
  unblocked : sigismember (x.unblocked i) g.signo = true
  kills : x.effectiveDisposition g.signo = .kill

/-- PIPE and XFSZ are fatal now or when taken, dropped or held back. -/
theorem Ready.post {x : State} {number more now} (plain : Ready x i)
    (raised : number = SIGPIPE ∨ number = SIGXFSZ) :
    let g : SigInfo := ⟨(x.task i).tid, false, number, some SI_USER, more, none⟩
    let y := postSignal g now x
    (∃ pending, y = setGroupExit (.killed number) { x with pending := pending })
      ∨ (y = { x with pending := x.pending ++ [g] } ∧ Doomed x i g)
      ∨ ∃ pending, y = { x with pending := pending } ∧ Ready y i := by
  intro g y
  have all : flushSignals [] x = x := by simp [flushSignals, List.filter_eq_self.2]
  have queued : queueSignal g (flushSignals [] x) =
      if x.keepsSignal g then { x with pending := x.pending ++ [g] } else x := by
    have once : isQueueable g = false := by obtain rfl | rfl := raised <;> rfl
    simp [all, queueSignal, once]
  have halts : x.disposition number ≠ .stop := by
    simp only
      [State.disposition, show stopSignals.contains number = false by obtain rfl | rfl := raised <;> rfl]
    repeat' split
    all_goals simp_all
  have handled := plain.noHandlers number
  have named : x.tasks.find? (·.tid == g.target) = some (x.task i) := by rw [plain.own]; simp [g]
  have fatal : x.isFatal g = (x.keepsSignal g && x.disposition number == .kill
      && !sigismember (x.task i).blocked number) := by
    rw [State.isFatal, plain.own]; simp [KernelTask.accepts, isFor, g]
  have result : y = if x.isFatal g && (now || false) then
      setGroupExit (.killed number) (queueSignal g x) else queueSignal g (flushSignals [] x) := by
    obtain rfl | rfl := raised <;> rfl
  rw [all] at queued result
  rw [result, queued]
  cases kept : x.keepsSignal g
  · exact .inr (.inr ⟨x.pending, by simp [fatal, kept], by simpa [fatal, kept] using plain⟩)
  cases spared : x.isFatal g
  case true =>
    cases now
    case true => exact .inl ⟨_, rfl⟩
    refine .inr (.inl ⟨rfl, ⟨rfl, rfl⟩, rfl, ?_, ?_⟩)
    · obtain rfl | rfl := raised <;> simp_all [State.unblocked, sigismember, Bits.bit, g]
    · simp_all [State.keepsSignal, State.effectiveDisposition, g]
      exact kept
  have blocked : sigismember (x.task i).blocked number = true := by
    cases e : x.disposition number <;>
      simp_all [State.keepsSignal, State.effectiveDisposition, g]
  exact .inr (.inr ⟨_, rfl, { plain with
    held := List.forall_mem_append.2 ⟨plain.held, List.forall_mem_singleton.2 blocked⟩ }⟩)

theorem ends_again {x : State} {status} (dying : x.groupExit = some status) :
    (setGroupExit status x).groupExit = some status := by
  rw [setGroupExit, dying]
  cases status <;> rfl

theorem processEnd_wp {status final} (root : v.kernel.isRoot = true) (alone : v.kernel.alone = true)
    (ends : (setGroupExit status v.kernel).groupExit = some final)
    (post : goal.post v.trace final) :
    KernelProgWp f S.linux W goal i Q (.exit (.thread (processEnd i status))) pins v := by
  rw [KernelProgWp, processEnd, if_pos (by exact Bool.and_eq_true_iff.2 ⟨root, alone⟩)]
  refine ⟨id, ?_⟩
  show goal.Ended _ (setGroupExit status v.kernel).groupExit
  rw [ends]
  exact post

theorem doomed_wp {result status pending} (plain : Ready v.kernel i)
    (granted : v.Intact S.linux pins) (dies : goal.post v.trace status) :
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins
      { v with kernel := setGroupExit status { v.kernel with pending := pending } } := by
  generalize e : setGroupExit status { v.kernel with pending := pending } = y
  have dying : y.groupExit = some status := by rw [← e, setGroupExit, plain.alive]; rfl
  have last : (removeTask i y).tasks.isEmpty = true := by
    have own := plain.own
    unfold State.task at own
    cases found : v.kernel.tasks.find? (·.thread == i) <;> rw [found] at own
    · simp [← e, removeTask, setGroupExit, own, KernelTask.new]
    · simpa [← e, removeTask, setGroupExit, own] using List.find?_some found
  have bare : (v.kernel.writesFiles = false ∧ v.kernel.alone = true) ∧
    ((v.kernel.task i).clearChildTid =
      0#64 ∧ (v.kernel.task i).robustList = 0#64) ∧ (v.kernel.task i).exposed = false := by
    have unseen := plain.unseen
    rw [State.exitObservable, plain.own] at unseen
    simpa using unseen
  have task : y.task i = v.kernel.task i := e ▸ rfl
  have kept : View.Intact S.linux { v with kernel := y } pins := e ▸ granted
  have ends {k : State → M UserRegs} : KernelProgWp f S.linux W goal i Q
      ((unlessGroupExit i).bind k) pins { v with kernel := y } := by
    refine get_wp kept ?_
    simp only [KernelProg.bind, dying]
    refine ⟨⟨by simp [View.Intact, KernelReq.pinnedAfter],
      fun _ => switchTo_alone (e ▸ plain.stores.2)⟩, ?_⟩
    simp only [KernelProg.bind, last, releaseThreadMemory, exitRobustList, bare, task,
      ThreadGroup.dying, dying]
    refine ⟨⟨by simp [View.Intact, KernelReq.pinnedAfter], id⟩, ?_⟩
    simp only [KernelProg.bind, show (removeTask i y).writesFiles = false from e ▸ bare.1.1]
    subst e
    exact processEnd_wp plain.root bare.1.2 (ends_again dying) dies
  refine get_wp kept ?_
  simp only [exitOrDeliver, refreshRseq, task, plain.noSequences, plain.uncut,
    show y.spuriouslyWoken = [] from e ▸ plain.unwoken]
  cases y.mustDeliver i
  · cases y.signalPending i <;> exact ends
  · refine get_wp kept fun _ _ => ?_
    simp only [KernelProg.bind, State.deliveryFuel, Nat.add_right_comm _ 2, deliverLoop, void, bind,
      bind_assoc']
    exact ends

theorem unseenEnd_wp {status} (alive : v.kernel.groupExit = none)
    (unseen : v.kernel.exitObservable = false) (root : v.kernel.isRoot = true)
    (alone : v.kernel.alone = true) (granted : v.Intact S.linux pins)
    (post : goal.post v.trace status) :
    KernelProgWp f S.linux W goal i Q (exitGroup i status) pins v := by
  refine change_wp rfl ⟨granted, id⟩ ?_
  simp only [ThreadGroup.dying, alive, unseen]
  show KernelProgWp _ _ _ _ _ _ (.exit (.thread _)) _ _
  rw [KernelProgWp, processEnd, if_pos (by exact Bool.and_eq_true_iff.2 ⟨root, alone⟩)]
  exact ⟨id, post⟩

theorem taken_wp {result g} (plain : Ready v.kernel i) (doomed : Doomed v.kernel i g)
    (granted : v.Intact S.linux pins) (dies : goal.post v.trace (.killed g.signo)) :
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins
      (holding v (v.kernel.pending ++ [g])) := by
  generalize e : holding v (v.kernel.pending ++ [g]) = w
  have kept : w.Intact S.linux pins := e ▸ granted
  have task : w.kernel.task i = v.kernel.task i := e ▸ rfl
  have alive : w.kernel.groupExit = none := e ▸ plain.alive
  have going : w.kernel.stopped = false := e ▸ plain.going
  have held : w.kernel.pending = v.kernel.pending ++ [g] := e ▸ rfl
  have kills : w.kernel.effectiveDisposition g.signo = .kill := e ▸ doomed.kills
  have free := doomed.unblocked
  have due : w.kernel.mustDeliver i = true := by
    simp_all [State.mustDeliver, State.unblocked, isFor, doomed.own]
  have all : w.kernel.deliverable i true = v.kernel.unblocked i := by
    simp [State.deliverable, State.unblocked, ThreadGroup.dying, alive, task]
  have next : w.kernel.nextSignal i (v.kernel.unblocked i) = some g := by
    simp only [State.nextSignal, task, held, List.filter_append, plain.nothing]
    simp [free, isFor, doomed.own]
  have handled {set} : (dequeueSignal i set w.kernel).disposition g.signo ≠ .handle :=
    e ▸ plain.noHandlers _
  have taken : dequeueForDelivery i true w.kernel =
      dequeueSignal i (v.kernel.unblocked i) w.kernel := by
    simp [dequeueForDelivery, going, all, next, kills, Option.filter, doomed.untimed, spendHandler,
      handled]
  refine get_wp kept ?_
  simp only [exitOrDeliver, refreshRseq, task, plain.noSequences, plain.uncut, due]
  refine get_wp kept fun _ _ => ?_
  simp only [KernelProg.bind, State.deliveryFuel, Nat.add_right_comm _ 2, deliverLoop, void, bind,
    unlessGroupExit, bind_assoc']
  refine get_wp kept ?_
  simp only [alive, pure, KernelProg.bind]
  refine change_wp taken ⟨kept, switchTo_kept rfl rfl rfl⟩ ?_
  simp only [going, all, next, checkTimer, lookUpAction, doomed.untimed, Option.isSome,
    Bool.and_false, Bool.false_eq_true, if_false, if_true, pure, KernelProg.bind, kills]
  subst e
  exact unseenEnd_wp plain.alive plain.unseen plain.root plain.stores.2 granted dies

/-- **A signal that a reply brings** ends the process, or is dropped or held back and the call
returns. -/
theorem incur_wp {number result} (plain : Ready v.kernel i) (granted : v.Intact S.linux pins)
    (raised : number = SIGPIPE ∨ number = SIGXFSZ) (dies : goal.post v.trace (.killed number))
    (rest : ∀ pending, Ready (holding v pending).kernel i →
      Resumed Q (returned u result) (holding v pending)) :
    KernelProgWp f S.linux W goal i Q
      ((raiseOnSelf i none number).bind fun _ => syscallReturn i u result) pins v := by
  refine get_wp granted (get_wp granted fun _ _ _ _ => ?_)
  have unspared {a b c} : ¬([SIGKILL, SIGSTOP].contains number && a && b && c) = true := by
    obtain rfl | rfl := raised <;> nofun
  have stands {g now} : killDuringDump g now v.kernel = v.kernel := by
    simp [killDuringDump, State.dumping, plain.alive]
  have sent {g a now} : arrive g now a v.kernel = pick g v.kernel (postSignal g a v.kernel) := by
    simp [arrive, stands, State.exiting, plain.alive]
  obtain ⟨pending, doomed⟩ | ⟨held, doomed⟩ | ⟨pending, held, plain⟩ := plain.post raised
  · exact change_wp ((if_neg unspared).trans (sent.trans doomed))
      ⟨granted, switchTo_kept rfl rfl rfl⟩ (doomed_wp plain granted dies)
  · exact change_wp ((if_neg unspared).trans (sent.trans held)) ⟨granted, switchTo_kept rfl rfl rfl⟩
      (taken_wp plain doomed granted dies)
  · rw [held] at plain
    exact change_wp ((if_neg unspared).trans (sent.trans held)) ⟨granted, switchTo_kept rfl rfl rfl⟩
      (finish_wp plain granted (rest pending plain))

/-! ## Into the call -/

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
  cases c with
  | exit => exact absurd rfl other
  | openat =>
    refine systemCall_wp rax (passes .openat (by simp [doppioCalls])) rfl ?_
    rw [dispatch, callNumber, rax]
    exact rest
  | read =>
    refine systemCall_wp rax (passes .read (by simp [doppioCalls])) rfl ?_
    rw [dispatch, callNumber, rax]
    exact rest
  | mmap =>
    refine systemCall_wp rax (passes .mmap (by simp [doppioCalls])) rfl ?_
    rw [dispatch, callNumber, rax]
    exact rest
  | madvise =>
    refine systemCall_wp rax (passes .madvise (by simp [doppioCalls])) rfl ?_
    rw [dispatch, callNumber, rax]
    exact rest
  | write =>
    refine systemCall_wp rax (passes .write (by simp [doppioCalls])) rfl ?_
    rw [dispatch, callNumber, rax]
    exact rest

/-! ## Calls that change the address space

`mmap` and `madvise` pin nothing and ask the world nothing. `Runs` follows them step by step. -/

variable (f W goal i S) in
/-- From `v` the code `c` runs to the end, and `P` or `E` holds then. After each step the state
satisfies `I`. -/
def Runs {α : Type} (I : State → Prop) : M α → View interface State →
    (α → View interface State → Prop) → (Errno → View interface State → Prop) → Prop
  | .ret a, v, P, _ => P a v
  | .exit (.fail error), v, _, E => E error v
  | .exit _, _, _, _ => False
  | .ask q k, v, P, E => q.pinnedAfter (S.linux.space v.kernel) [] = [] ∧
    KernelWp f S.linux W goal i [] v q fun a y => I y.kernel ∧ Runs I (k a) y P E

/-- What `changingSpace` tests after each step, with nothing to test. -/
def Undisturbed (x : State) : Prop := x.seeds = [] ∧ x.expectedFaults = []

namespace Runs
variable {α β : Type} {I : State → Prop} {P : α → View interface State → Prop}
  {E : Errno → View interface State → Prop} {P' : β → View interface State → Prop}

local notation "Run" => Runs f W goal i S

theorem mono {P₂ : α → View interface State → Prop} {E₂ : Errno → View interface State → Prop}
    (p : ∀ a y, P a y → P₂ a y) (e : ∀ a y, E a y → E₂ a y) :
    ∀ {c : M α} {v}, Run I c v P E → Run I c v P₂ E₂
  | .ret _, _, w => p _ _ w
  | .exit (.fail _), _, w => e _ _ w
  | .exit (.thread _), _, w | .exit .unmodelled, _, w => w
  | .ask _ _, _, w => w.imp_right (kernelWp_mono · fun _ _ => And.imp_right (mono p e))

theorem bind {k : α → M β} : ∀ {c : M α} {v},
    Run I c v (fun a y => Run I (k a) y P' E) E → Run I (c.bind k) v P' E
  | .ret _, _, w => w
  | .exit (.fail _), _, w => w
  | .exit (.thread _), _, w | .exit .unmodelled, _, w => w
  | .ask _ _, _, w => w.imp_right (kernelWp_mono · fun _ _ => And.imp_right bind)

theorem attempt {k : OrError α → M β} : ∀ {c : M α} {v},
    Run I c v (fun a y => Run I (k (.ok a)) y P' E) (fun e y => Run I (k (.error e)) y P' E) →
      Run I (c.attempt.bind k) v P' E
  | .ret _, _, w => w
  | .exit (.fail _), _, w => w
  | .exit (.thread _), _, w | .exit .unmodelled, _, w => w
  | .ask _ _, _, w => w.imp_right (kernelWp_mono · fun _ _ => And.imp_right attempt)

/-- `changingSpace` tests nothing if no call is under way. -/
theorem changing : ∀ {c : M U64} {v} {P E}, Run Undisturbed c v P E →
    Run (fun _ => True) (changingSpace c) v P E
  | .ret _, _, _, _, w => w
  | .exit (.fail _), _, _, _, w => w
  | .exit (.thread _), _, _, _, w | .exit .unmodelled, _, _, _, w => w
  | .ask q k, v, P, E, w => by
    refine ⟨w.1, kernelWp_mono w.2 fun a y ⟨calm, rest⟩ => ⟨trivial, rfl, ⟨rfl, id⟩, trivial, ?_⟩⟩
    simp only [KernelProg.bind, calm.1, calm.2, List.all_nil, demand, Bool.and_self, if_true, pure]
    exact changing rest

/-- **Back to the way out of a call**: the result is a word, an error or not. -/
theorem wp {P : U64 → View interface State → Prop}
    (rest : ∀ a y, P a y → KernelProgWp f S.linux W goal i Q (syscallReturn i u a) [] y) :
    ∀ {c : M U64} {v}, Run I c v P (fun error y => P (negErrno error) y) →
      KernelProgWp f S.linux W goal i Q ((toWord c).bind (syscallReturn i u)) [] v
  | .ret _, _, w => rest _ _ w
  | .exit (.fail _), _, w => rest _ _ w
  | .exit (.thread _), _, w | .exit .unmodelled, _, w => w.elim
  | .ask q k, v, w => by
    refine kernelWp_mono w.2 fun a y h => ?_
    rw [w.1]
    exact wp rest h.2

/-! ### Steps -/

theorem get {k : State → M α} (calm : I v.kernel) (rest : Run I (k v.kernel) v P E) :
    Run I (User.get.bind k) v P E := ⟨rfl, ⟨rfl, id⟩, calm, rest⟩

theorem getMm {k : MmState → M α} (calm : I v.kernel) (rest : Run I (k v.kernel.mm) v P E) :
    Run I (Linux.getMm.bind k) v P E := ⟨rfl, ⟨rfl, id⟩, calm, rest⟩

/-- A change of the address space leaves the process current. -/
theorem modifyMm {g : MmState → MmState} {k : Unit → M α} (calm : I (onMm g v.kernel))
    (rest : Run I (k ()) { v with kernel := onMm g v.kernel } P E) :
    Run I ((Linux.modifyMm g).bind k) v P E :=
  ⟨rfl, ⟨rfl, switchTo_kept rfl rfl rfl⟩, calm, rest⟩

theorem getModifyMm {g : MmState → MmState} {k : MmState → M α} (calm : I (onMm g v.kernel))
    (rest : Run I (k v.kernel.mm) { v with kernel := onMm g v.kernel } P E) :
    Run I ((Linux.getModifyMm g).bind k) v P E :=
  ⟨rfl, ⟨rfl, switchTo_kept rfl rfl rfl⟩, calm, rest⟩

theorem choose {c : KernelChoice} {k : c.Ans → M α} (calm : I v.kernel)
    (rest : ∀ a, c.allows a = true → Run I (k a) v P E) :
    Run I ((Linux.choose c).bind k) v P E := ⟨rfl, fun a allowed => ⟨calm, rest a allowed⟩⟩

theorem drain {k : Unit → M α} (calm : I v.kernel) (rest : Run I (k ()) v P E) :
    Run I (Linux.drain.bind k) v P E := ⟨rfl, calm, rest⟩

theorem demand {ok : Bool} {k : Unit → M α} (holds : ok = true) (rest : Run I (k ()) v P E) :
    Run I ((Linux.demand ok).bind k) v P E := by rw [holds]; exact rest

theorem failIf {b : Bool} {error : Errno} {k : Unit → M α} (yes : b = true → E error v)
    (no : b = false → Run I (k ()) v P E) : Run I ((Linux.failIf b error).bind k) v P E := by
  cases b
  · exact no rfl
  · exact yes rfl

theorem when {b : Bool} {m : M Unit} {k : Unit → M α} (yes : b = true → Run I (m.bind k) v P E)
    (no : b = false → Run I (k ()) v P E) : Run I ((Linux.when b m).bind k) v P E := by
  cases b
  · exact no rfl
  · exact yes rfl

/-- What a request does to the state, given the answer `s`. -/
def handOver (want : MmState → AllocRequest) (give : PageRange → MmState → MmState)
    (s : Settlement) (x : MmState) : MmState :=
  let given := s.pages.map fun p => liftStack (want x).removed.contains (give p x)
  { splitStack (want x).splits (given.getD x) with
    allocHistory := (want x, s.pages) :: x.allocHistory }

/-- **A request to the allocator**, with no mapping of a file to let go. The answer `s` may be a place that
fits, a place that does not, or a refusal, of which the world hears. -/
theorem allocate {hint : PageRange} {limit : Option Nat} {want : MmState → AllocRequest}
    {give : PageRange → MmState → MmState} {k : AllocResult → M α} (calm : I v.kernel)
    (files : v.kernel.files = []) (told : ∀ trace, goal.allowed trace)
    (rest : ∀ choice s y, s = settle .any want choice v.kernel →
      y = { v with kernel := onMm (handOver want give s) v.kernel } → I y.kernel ∧
      ((∀ p, s.pages = some p → Run I (k (.granted v.kernel.mm p)) y P E) ∧
        (s.pages = none → Run I (k (.refused v.kernel.mm none)) y P E) ∧
        ∀ error, s.pages = none → s.verdict = .refuse error →
          Run I (k (.refused v.kernel.mm (some error)))
            (y.note (.notice i ((want v.kernel.mm).refusal v.kernel.mm error))) P E)) :
    Run I ((Linux.allocate .any hint limit want give).bind k) v P E := by
  refine ⟨rfl, fun choice _ => ⟨calm, rfl, ⟨rfl, switchTo_kept rfl rfl rfl⟩, ?_⟩⟩
  have ⟨calm', granted, missed, refused⟩ := rest choice _ _ rfl rfl
  refine ⟨calm', ?_⟩
  have none_of (error) (h : (settle .any want choice v.kernel).verdict = .refuse error) :
      (settle .any want choice v.kernel).pages = none := by
    show AllocRequest.outcome _ _ (settle .any want choice v.kernel).verdict = none
    rw [h]
    rfl
  show Runs _ _ _ _ _ _ (KernelProg.bind (match (settle .any want choice v.kernel).verdict,
    (settle .any want choice v.kernel).pages with
    | .allow _, some p => _
    | .allow _, none => _
    | .refuse error, _ => _) k) _ _ _
  cases verdict : (settle .any want choice v.kernel).verdict with
  | allow first =>
    cases pages : (settle .any want choice v.kernel).pages with
    | none => exact missed pages
    | some p =>
      simp only [releaseFileMaps, files, List.filter_nil, List.map_nil, List.isEmpty_nil,
        Bool.not_true, Linux.when, Bool.false_eq_true, if_false]
      exact granted p pages
  | refuse error =>
    have pages := none_of error verdict
    rw [pages]
    exact ⟨rfl, told _, calm', refused error pages verdict⟩

end Runs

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
  rw [regs, Table.get_set', if_neg h', Table.get_set', if_neg h]
  exact here.gpr r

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
    cases r <;> simp only [Agree.gpr, Table.get_set', reduceCtorEq, if_true, if_false] <;>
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
  due w reached := honest.covers _ _ _ reached asks
  offered w reached due :=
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
