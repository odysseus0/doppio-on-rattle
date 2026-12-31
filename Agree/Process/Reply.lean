-- The lemmas of this file adapt Rattle's proof of its demo, Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import Agree.Process.Kernel
public import X86User.Exec.SystemRegs

/-!
# A request to the world, its reply, and a signal that the reply brings

In Rattle's model a system call may ask the world: it sends a request and goes on with the reply. `Exchange` says that
a request is allowed, that a reply comes, and what follows from each reply. `handOver_wp` sends one from a process
with a single thread. A reply may bring SIGPIPE or SIGXFSZ, and `incur_wp` follows such a signal to the end of the
process or back to the program. `finish_wp` is the way back from the call.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel)

/-! ## A request -/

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
  refine change_wp (ite_eq_left (beq_iff_eq.2 r.single)) ⟨granted, id⟩ ?_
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
  rw [KernelProgWp, processEnd, ite_eq_left (by exact Bool.and_eq_true_iff.2 ⟨root, alone⟩)]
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
  rw [KernelProgWp, processEnd, ite_eq_left (by exact Bool.and_eq_true_iff.2 ⟨root, alone⟩)]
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
    Bool.and_false, Bool.false_eq_true, ite_false, ite_true, pure, KernelProg.bind, kills]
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
  · exact change_wp ((ite_eq_right unspared).trans (sent.trans doomed))
      ⟨granted, switchTo_kept rfl rfl rfl⟩ (doomed_wp plain granted dies)
  · exact change_wp ((ite_eq_right unspared).trans (sent.trans held)) ⟨granted, switchTo_kept rfl rfl rfl⟩
      (taken_wp plain doomed granted dies)
  · rw [held] at plain
    exact change_wp ((ite_eq_right unspared).trans (sent.trans held)) ⟨granted, switchTo_kept rfl rfl rfl⟩
      (finish_wp plain granted (rest pending plain))

end

end Agree
