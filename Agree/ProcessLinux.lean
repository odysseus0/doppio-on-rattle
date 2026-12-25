-- The lemmas under "From Rattle's proof of its demo" are Copyright 2026 Anthropic PBC.
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Execve.Loaded
public import X86User.Proofs.Fair
public import X86User.Proofs.Plain
public import X86User.Proofs.Tidy
public import X86Demo.ProofInfra.Program
public import X86Demo.ProofInfra.Proofs.Current
public import X86Demo.ProofInfra.Proofs.Holds
public import X86Demo.ProofInfra.Proofs.Linear

/-!
# Linux around a quiet process

Rattle's demo proves rules for `write` and `exit_group` in `Proofs/Calls.lean` and `Program.lean`.
Those files do not compile with the Lean version that Doppio needs (one `rw` fails), so the few
lemmas needed here are repeated. `Quiet` replaces `State.Plain`, which also says that no file was
opened and so cannot hold after `openat`.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Sem X86.Insn

/-! ## From Rattle's proof of its demo -/

section
variable {h : UserConfig} {r : Regs}

theorem upper_half {a : U64} (high : a.field 47 17 = 0x1FFFF) : 2 ^ 64 - 2 ^ 47 ≤ a.toNat := by
  simp only [Bits.field, Bits.slice, Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Bits.toNat] at high ⊢
  omega

theorem masked_tf (mask : U64) (off : r.systemFlags.tf = false) :
    (SystemFlags.ofBits (r.rflags &&& mask)).tf = false := by
  simp [SystemFlags.ofBits, Regs.rflags, Flags.toBits, SystemFlags.toBits, Bits.ofFlags, off,
    Bits.setBit, Bits.splice, Bits.slice, Bits.zext, Bits.bit, Bits.ofBool]

theorem restoreKept_same : ∀ x, RestoreKept x x
  | none => trivial
  | some _ => .inr ⟨_, rfl, fun _ => id⟩

/-- The registers on entry to the kernel. -/
def kernelEntry (r : Regs) (ssp : U64) (t : Tracker) (line : Loc) : Regs :=
  { r with
    gpr := (r.gpr.set .rcx r.rip).set .r11 r.rflags, rip := r.lstar, cpl := 0#2
    flags := .ofBits (r.rflags &&& ~~~r.fmask), systemFlags := .ofBits (r.rflags &&& ~~~r.fmask)
    cs := .flatCode64 { r.star.kernel with rpl := 0#2 } 0#2
    ss := .flatData (r.star.kernel.plus 1#13) 0#2, ssp := ssp, monitored := line
    cet.kernel.tracker := t }

theorem called (o : Ordinary h r) {n ssp t line} :
    SyscallEntry r (kernelEntry { r with user := User.fetched r.user n } ssp t line) :=
  ⟨rfl, ⟨(congrArg (fun x : HiddenRegs => { x with monitored := line }) o.hidden :), rfl⟩,
    rfl, rfl, rfl, o.user.data, rfl, rfl, rfl⟩

theorem runs_systemCall {s : WpEnv} {x Q} (o : Ordinary s.config r)
    (k : ∀ ssp t line, Q () (kernelEntry r ssp t line) x) : s.Runs execSyscall r x Q := by
  have enabled := o.system.syscall
  have long := o.system.longMode
  have entry := o.system.lstar
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at enabled long entry
  have canonical := canonical_high (r := r) (upper_half entry.1)
  have shadow : r.shadowEnabled = false := by
    simp [Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
  have checked : checkFastTarget r.lstar s.env r = .ret ((), r) :=
    bind_done rfl (when_done (bind_done (o.linearCode canonical) rfl))
  have tracked ssp line :
      s.Runs (setTracker .waiting) (kernelEntry r ssp r.cet.kernel.tracker line) x Q :=
    .bind (.done rfl (.when (fun _ => k _ _ _) fun _ => k _ _ _))
  have ⟨line, noted⟩ :
      ∃ line, noteFarTransfer s.env r = .ret ((), { r with monitored := line }) := by
    cases ends : s.env.cpu.hasQuirk .farTransferEndsMonitor
    · exact ⟨_, bind_done rfl (when_false ends)⟩
    · exact ⟨[], bind_done rfl (ends ▸ rfl)⟩
  refine .bind (.done rfl ?_)
  rw [enabled.1, enabled.2, long.1.1.2]
  refine .bind (.done rfl (.bind (.done o.dropHeldHits (.bind (.done rfl ?_)))))
  rw [stackBits, o.long, if_pos rfl]
  refine .bind (.done checked ?_)
  rw [canonical]
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.bind (.done rfl ?_))))))))
  rw [widenFrom, o.long]
  refine .bind (.bind (.done rfl ?_))
  rw [o.long]
  refine .done (bind_done noted rfl) (.done rfl (.bind ?_))
  rw [enterShadowFast, Regs.shadowActive, shadow]
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.when (fun _ => ?_) fun _ => ?_))))))
  all_goals exact tracked _ _

end

section
variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {pins : List Pin} {S : Scope}

theorem kernelWp_mono {κ : Type} {K : Kernel interface κ} {pins v} :
    {q : KernelReq interface κ} → {P Q : q.Ans → View interface κ → Prop} →
      KernelWp f K W goal i pins v q P →
    (∀ a y, P a y → Q a y) → KernelWp f K W goal i pins v q Q
  | .peek _, _, _, w, _ | .rmw .., _, _, w, _ | .spawn .., _, _, w, _ | .exec .., _, _, w, _ => w
  | .unpin _, _, _, w, k | .drain, _, _, w, k | .drainOther _, _, _, w, k
  | .flushCode _, _, _, w, k => k _ _ w
  | .getModify _, _, _, w, k | .pin _, _, _, w, k | .block _, _, _, w, k | .fork _, _, _, w, k
  | .notify _, _, _, w, k | .send .., _, _, w, k => ⟨w.1, k _ _ w.2⟩
  | .choose _, _, _, w, k => fun a allowed => k _ _ (w a allowed)
  | .scanNonzero .., _, _, w, k => fun used => ⟨(w used).1, k _ _ (w used).2⟩
  | .pinRead _, _, _, w, k | .pinLoose _, _, _, w, k =>
    ⟨w.1, fun seen same => k _ _ (w.2 seen same)⟩
  | .load .., _, _, w, k => ⟨w.1, fun seen same => ⟨(w.2 seen same).1, k _ _ (w.2 seen same).2⟩⟩
  | .store .., _, _, w, k => ⟨w.1, w.2.1, k _ _ w.2.2⟩
  | .receive .., _, _, w, k => ⟨w.1, fun x reached => ⟨(w.2 x reached).1, (w.2 x reached).2.1,
    fun a y z fits replies => ((w.2 x reached).2.2 a y z fits replies).imp_right (k _ _)⟩⟩

/-- `Q` holds whatever became of the state that `clobberOnReturn` may change. -/
def Resumed (Q : UserRegs → View interface State → Prop) (u : UserRegs)
    (v : View interface State) : Prop :=
  ∀ junk, Q (clobber u junk) v

theorem get_wp {k : State → M UserRegs} (granted : v.Intact S.linux pins)
    (rest : KernelProgWp f S.linux W goal i Q (k v.kernel) pins v) :
    KernelProgWp f S.linux W goal i Q (get.bind k) pins v :=
  ⟨⟨granted, id⟩, rest⟩

theorem change_wp {g : State → State} {k : State → M UserRegs} {x : State} (new : g v.kernel = x)
    (keeps : v.Keeps S.linux i { v with kernel := x } pins)
    (rest : KernelProgWp f S.linux W goal i Q (k v.kernel) pins { v with kernel := x }) :
    KernelProgWp f S.linux W goal i Q ((getModifyState g).bind k) pins v :=
  ⟨new ▸ keeps, new ▸ rest⟩

theorem inSet_not {set : U64} {number} (held : sigismember set number = true) :
    sigismember (~~~set) number = false := by
  simp_all [sigismember, Bits.bit]

def returned (u : UserRegs) (result : U64) : UserRegs := { u with gpr := u.gpr.set .rax result }

theorem systemCall_wp {number : U64} (rax : u.gpr.get .rax = number)
    (passes : ∀ args, (v.kernel.task i).seccomp (number.field 0 32) args = none)
    (other : (number.field 0 32 == Sysno.restart_syscall.number) = false)
    (wp : KernelProgWp f S.linux W goal i Q (dispatch .any S i u) [] v) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine get_wp rfl ?_
  simp only [callNumber, rax, other, passes]
  exact wp

theorem dispatch_exitGroup (number : u.gpr.get .rax = 231#64) :
    dispatch .any S i u =
      (toWord (exitGroup i (.exited ((u.gpr.get .rdi).slice 0 8)))).bind (syscallReturn i u) := by
  rw [dispatch, callNumber, number]
  rfl

theorem kernelWp_intact {q P} (granted : v.Intact S.linux pins)
    (w : KernelWp f S.linux W goal i pins v q P) : v.Grants S.linux q.ranges ∧
      KernelWp f S.linux W goal i pins v q fun a y =>
        P a y ∧ y.Intact S.linux (q.pinnedAfter (S.linux.space v.kernel) pins) := by
  cases q <;> simp_all +contextual [KernelWp, View.Keeps, View.Intact, View.Grants, View.note,
    KernelReq.ranges, KernelReq.pinnedAfter, Pin.intact, Buffer.pin]
  all_goals grind

/-- The stack does not grow for a call whose buffers are promised. -/
theorem paging_wp {c} (granted : v.Intact S.linux pins)
    (w : KernelProgWp f S.linux W goal i Q c pins v) :
    KernelProgWp f S.linux W goal i Q (growingStack [] c) pins v := by
  induction c generalizing pins v with
  | ret | exit => exact w
  | ask q k ih =>
    have ⟨grants, next⟩ := kernelWp_intact granted w
    have rest : KernelProgWp f S.linux W goal i Q (.ask q fun a => growingStack [] (k a)) pins v :=
      kernelWp_mono next fun a y h => ih a h.2 h.1
    cases q
    case peek | rmw => exact w.elim
    case pinRead | pin | pinLoose | load | store =>
      have reached := MmState.reached (Bool.and_eq_true_iff.1 grants).1
      refine get_wp granted ?_
      simp only [KernelReq.ranges, List.filter, reached]
      exact rest
    all_goals exact rest

/-! ## A quiet process -/

theorem kernelProgWp_mono {κ : Type} {K : Kernel interface κ} {P Q : UserRegs → View interface κ → Prop}
    (k : ∀ u v, P u v → Q u v) : ∀ {c : KernelProg interface κ UserRegs} {pins v},
      KernelProgWp f K W goal i P c pins v → KernelProgWp f K W goal i Q c pins v
  | .ret _, _, _, w => k _ _ w
  | .exit (.fail _), _, _, w | .exit (.thread _), _, _, w | .exit .unmodelled, _, _, w => w
  | .ask _ _, _, _, w => kernelWp_mono w fun _ _ => kernelProgWp_mono k


/-- The process has one thread and handles no signal, and no signal is due. This is Rattle's
`State.Plain` without what it says of open files, which `openat` changes. -/
structure Quiet (x : State) (i : Nat) : Prop where
  alive : x.groupExit = none
  going : x.stopped = false
  unseen : x.exitObservable = false
  noSequences : (x.task i).rseq = 0#64
  held : ∀ g, g ∈ x.pending → sigismember (x.task i).blocked g.signo
  own : x.tasks = [x.task i]
  uncut : (x.task i).sigpending = false
  root : x.isRoot
  mayExit : (x.task i).seccomp.Passes .exit_group

theorem Quiet.of_plain {x : State} {i : Nat} (p : x.Plain i) : Quiet x i :=
  ⟨p.alive, p.going, p.unseen, p.noSequences, p.held, p.own, p.uncut, p.root, p.unfiltered.2⟩

theorem Quiet.calm {x : State} (q : Quiet x i) : x.signalPending i = false := by
  simp only [State.signalPending, ThreadGroup.dying, q.alive, q.going, q.uncut]
  exact List.any_eq_false.2 fun g held => by simp [State.unblocked, inSet_not (q.held g held)]

theorem Quiet.stores {x : State} (q : Quiet x i) : x.writesFiles = false ∧ x.alone = true := by
  have unseen := q.unseen
  simp only [State.exitObservable, Bool.or_eq_false_iff, Bool.not_eq_false'] at unseen
  exact unseen.1

theorem Quiet.resume (q : Quiet v.kernel i) (granted : v.Intact S.linux pins)
    (post : Resumed Q u v) : KernelProgWp f S.linux W goal i Q (exitToUser i u) pins v := by
  refine get_wp granted ?_
  simp only [KernelProg.bind, pure, q.alive, returnLive, refreshRseq, q.noSequences]
  exact fun _ _ => post ..

theorem Quiet.interrupt (q : Quiet v.kernel i) (post : Resumed Q u v) :
    KernelProgWp f S.linux W goal i Q (enter .any S i u .interrupt) [] v := q.resume rfl post

theorem Quiet.pageFault (q : Quiet v.kernel i) {la : U64} {acc : Access} {cause : PageFaultCause}
    (promised : (v.kernel.space.lookup acc.kind la.toNat).isSome) (post : Resumed Q u v) :
    KernelProgWp f S.linux W goal i Q (enter .any S i u (.fault (.pageFault la acc cause))) []
      v := by
  refine get_wp rfl ?_
  rw [if_pos promised]
  exact q.resume rfl post

/-- **`exit_group`** ends the process with the low byte of RDI as its status. -/
theorem Quiet.exit (q : Quiet v.kernel i) (number : u.gpr.get .rax = 231#64)
    (post : goal.post v.trace (.exited ((u.gpr.get .rdi).slice 0 8))) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp number q.mayExit rfl ?_
  rw [dispatch_exitGroup number]
  refine change_wp rfl ⟨rfl, id⟩ ?_
  simp only [KernelProg.bind, ThreadGroup.dying, q.alive, q.unseen]
  show KernelProgWp _ _ _ _ _ _ (.exit (.thread _)) _ _
  rw [KernelProgWp, processEnd, if_pos (by exact Bool.and_eq_true_iff.2 ⟨q.root, q.stores.2⟩)]
  exact ⟨id, post⟩


end
end Agree
