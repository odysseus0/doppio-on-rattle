module

public import Agree.ProcessRun
public import Agree.ProcessAgain
public import Agree.Moves
public import X86Demo.ProofInfra.Proofs.Insn
public import Doppio.Headline.Safety

/-!
# Doppio's guarantee on Rattle's Linux

This file joins the two headline theorems about Doppio's binary, `Safety` and `Soundness`, with
`carried`. What is not proved yet is a hypothesis of `doppio_carried`:

* `Reads`: at each address, Rattle's decoder reads the instruction that Doppio's decoder reads, and
  the two models agree on it. `Agree/Reads` proves this for Doppio's binary;
* `Answers`: each answer of Rattle's Linux to a system call is one that Doppio's contract admits.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (MachineData StatusFlags Effects Operation Width)
open Doppio (Exits stepSafe Writable Readable noLabels sysNumber kernelTouch)
open Doppio.Bytes (Decoded)
open ConLecheX86.Start (Proc OsCall kernel)
open ConLecheX86.Check (V2.AllP)

/-! ## The two headline theorems in one -/

theorem allows_of_allP {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {post : Kraken.MachineState MachineData → Prop} : ∀ {e : Effects}, V2.AllP Rd Wr Ex post e →
      Allows (fun x => Wr x.toNat) post e := by
  intro e h
  induction e with
  | undefined _ ih => exact fun v => ih v (h v)
  | require_read_access _ _ ih | require_exec_access _ _ ih => exact ih () h.2
  | require_write_access _ _ ih => exact ⟨fun x low high => h.1 _ low high, ih () h.2⟩
  | _ => exact h

theorem allP_and {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {P Q : Kraken.MachineState MachineData → Prop} {e : Effects} (h : V2.AllP Rd Wr Ex P e)
    (h' : e.All Q) : V2.AllP Rd Wr Ex (fun m => P m ∧ Q m) e := by
  induction e with
  | done => exact ⟨h, h'⟩
  | undefined _ ih => exact fun v => ih v (h v) (h' v)
  | require_read_access _ _ ih | require_exec_access _ _ ih | require_write_access _ _ ih =>
    exact ⟨h.1, ih () h.2 h'⟩
  | _ => exact h

/-- The name in memory is unique. -/
theorem cstr_length {m : DataMem} {p : BitVec 64} {s t : List UInt8}
    (h : ConLecheX86.Start.CStr m p s) (h' : ConLecheX86.Start.CStr m p t) : t.length ≤ s.length := by
  refine Nat.le_of_not_lt fun more => h'.2.1 ?_
  have a := h.1 s.length (by simp)
  have b := h'.1 s.length (by simp; omega)
  rw [a] at b
  have e : (0 : UInt8) = t[s.length] := by simpa [List.getElem_append, more] using Option.some.inj b
  exact e ▸ List.getElem_mem more

theorem cstr_unique {m : DataMem} {p : BitVec 64} {s t : List UInt8}
    (h : ConLecheX86.Start.CStr m p s) (h' : ConLecheX86.Start.CStr m p t) : s = t := by
  have same : s.length = t.length := Nat.le_antisymm (cstr_length h' h) (cstr_length h h')
  refine List.ext_getElem same fun i a b => ?_
  have x := h.1 i (by simp; omega)
  have y := h'.1 i (by simp; omega)
  rw [x] at y
  simpa [List.getElem_append, a, b] using Option.some.inj y

theorem kernel_and {image : Nat → Prop} {c : OsCall} {t : MachineData}
    {input : Option ConLecheX86.Start.Input}
    {P Q : BitVec 64 → DataMem → Option ConLecheX86.Start.Input → Prop}
    (h : kernel image c t input P) (h' : kernel image c t input Q) :
    kernel image c t input fun a m i => P a m i ∧ Q a m i := by
  cases c with
  | openat =>
    obtain ⟨e, d, x, s, name, fails, opens⟩ := h
    obtain ⟨-, -, -, s', name', fails', opens'⟩ := h'
    cases cstr_unique name name'
    exact ⟨e, d, x, s, name, fun r n => ⟨fails r n, fails' r n⟩, fun r n => ⟨opens r n, opens' r n⟩⟩
  | read =>
    obtain ⟨f, e, d, x, m, k⟩ := h
    obtain ⟨f', e', -, -, -, k'⟩ := h'
    cases Option.some.inj (e.symm.trans e')
    exact ⟨f, e, d, x, m, fun mem ch => ⟨fun r n => ⟨(k mem ch).1 r n, (k' mem ch).1 r n⟩,
      fun bs small at_ => ⟨(k mem ch).2 bs small at_, (k' mem ch).2 bs small at_⟩⟩⟩
  | mmap =>
    obtain ⟨a, b, c, d, fails, maps⟩ := h
    obtain ⟨-, -, -, -, fails', maps'⟩ := h'
    exact ⟨a, b, c, d, fun r n => ⟨fails r n, fails' r n⟩, fun r n => ⟨maps r n, maps' r n⟩⟩
  | madvise =>
    rcases h with ⟨e, k⟩ | ⟨e, k⟩ <;> rcases h' with ⟨e', k'⟩ | ⟨e', k'⟩
    · exact .inl ⟨e, fun r => ⟨k r, k' r⟩⟩
    · rw [e] at e'; exact absurd e' (by decide)
    · rw [e] at e'; exact absurd e' (by decide)
    · exact .inr ⟨e, fun r m ch => ⟨k r m ch, k' r m ch⟩⟩
  | write => exact fun r => ⟨h r, h' r⟩
  | exit => exact h

theorem sysNumber_inj : ∀ {c c' : OsCall}, sysNumber c = sysNumber c' → c = c' := by
  intro c c' h
  cases c <;> cases c' <;> first | rfl | exact absurd h (by decide)

variable {f : Doppio.File} {args : List (List UInt8)} {p0 p : Proc}

theorem stepSafe_and {P Q : Proc → Prop} (h : stepSafe f args p0 p P) (h' : Doppio.step f p Q) :
    stepSafe f args p0 p fun q => P q ∧ Q q := by
  unfold stepSafe at h ⊢
  unfold Doppio.step at h'
  cases e : f.fetch p.m.pc with
  | none => simp only [e] at h
  | some dn =>
    obtain ⟨d, next⟩ := dn
    cases d with
    | syscall =>
      simp only [e] at h h' ⊢
      obtain ⟨touch, c, number, k⟩ := h
      obtain ⟨c', number', k'⟩ := h'
      cases sysNumber_inj (number.symm.trans number')
      refine ⟨touch, c, number, ?_⟩
      have both := kernel_and k k'
      simpa only [forall_and] using both
    | jcc cc distance => simp only [e] at h h' ⊢; exact ⟨h, h'⟩
    | instr i => simp only [e] at h h' ⊢; exact allP_and h h'

/-- A process at its exit takes no other step. -/
theorem exits_stuck {status : Nat} {P : Proc → Prop} (h : Exits f p status) :
    ¬ Doppio.step f p P := by
  obtain ⟨⟨next, e⟩, number, -⟩ := h
  unfold Doppio.step
  simp only [e]
  rintro ⟨c, number', k⟩
  cases sysNumber_inj (c := c) (c' := .exit) (number'.symm.trans number)
  exact k

/-! ## Doppio's process as a model -/

/-- What an instruction needs besides what `step` asks: `fits`, which other files ask for `bsr` and
`ret`. `starts` are the addresses at which the run
fetches: the decoders need not agree in the middle of an instruction. `calls` is what a system call
needs besides Doppio's contract (`CallFacts` in `ProcessKernel.lean`). -/
structure Side where
  starts : Int64 → Prop
  fits : ∀ {w : Width}, Std.Rco Int64 → Operation w → MachineData → Prop
  /-- It does not depend on the status flags. -/
  again : ∀ {w p k} {op : Operation w} {status : StatusFlags}, fits p op k →
    fits p op { k with status }
  calls : OsCall → MachineData → Prop := fun _ _ => True

def Side.Meets (side : Side) (f : Doppio.File) (p : Proc) : Prop :=
  letI := noLabels
  side.starts p.m.pc ∧ (∀ {w : Width} {op : Operation w} {next : Int64},
    f.fetch p.m.pc = some (.instr (.regular .W64 w op), next) →
    side.fits ⟨p.m.pc, next⟩ op p.m.data) ∧
  ∀ {next : Int64} {c : OsCall}, f.fetch p.m.pc = some (.syscall, next) →
    p.m.data.regs.rax.toNat = sysNumber c → side.calls c p.m.data

/-- Doppio's process, every access checked. -/
def doppio (f : Doppio.File) (args : List (List UInt8)) (p0 : Proc) (side : Side) : Model Proc where
  machine := Proc.m
  put p m := ⟨m, p.input⟩
  machine_put _ _ := rfl
  put_put _ _ _ := rfl
  step p post := stepSafe f args p0 p post ∧ side.Meets f p

/-- **`Safety` and `Soundness` speak of the same runs.** -/
theorem safe_and_sound {side : Side} {P : Proc → Nat → Prop}
    (safe : Eventually (doppio f args p0 side).step
      (fun q => side.starts q.m.pc ∧ ∃ status, Exits f q status) p)
    (sound : Eventually (Doppio.step f) (fun q => ∃ status, Exits f q status ∧ P q status) p) :
    Eventually (doppio f args p0 side).step
      (fun q => side.starts q.m.pc ∧ ∃ status, Exits f q status ∧ P q status) p := by
  induction safe with
  | done p here =>
    obtain ⟨start, _, here⟩ := here
    cases sound with
    | done _ there => exact .done _ ⟨start, there⟩
    | step _ mid now _ => exact absurd now (exits_stuck here)
  | step p mid now _ ih =>
    cases sound with
    | done _ there => exact .done _ ⟨now.2.1, there⟩
    | step _ mid' now' later =>
      exact .step _ _ ⟨stepSafe_and now.1 now', now.2⟩ fun y m => ih y m.1 (later y m.2)

/-- Where the side conditions always hold, `Safety` is enough. -/
theorem checked_of_safe {side : Side} {Q : Proc → Prop} (meets : ∀ p, side.Meets f p)
    (safe : Eventually (stepSafe f args p0) Q p) : Eventually (doppio f args p0 side).step Q p := by
  induction safe with
  | done p here => exact .done p here
  | step p mid now _ ih => exact .step p mid ⟨now, meets p⟩ ih

/-- The two models agree on a decoded instruction. -/
def Means (side : Side) (p : Std.Rco Int64) : Decoded → Instr → Prop
  | .syscall, i => i = .far .syscall
  | .jcc cc distance, i =>
    i = .branch (.jcc (cond cc) .b64 distance.toBitVec) ∧
      (p.upper + distance).toBitVec.toNat < 2 ^ 47
  | .instr (.regular .W64 _ op), i => letI := noLabels; CoversWhen (side.fits p op) p op i
  | .instr _, _ => False

/-- **The decoders agree** on the code of `f`, which is in memory as `code` says. This is what the
other files of this project prove instruction by instruction. -/
def Reads (f : Doppio.File) (side : Side) (code : List (Nat × List Byte)) (subset : InstrSet)
    (config : UserConfig) : Prop :=
  ∀ pc d next, side.starts pc → f.fetch pc = some (d, next) → ∃ bytes i,
    (∃ g ∈ code, ∃ before after, g.2 = before ++ (bytes ++ after) ∧
      pc.toBitVec.toNat = g.1 + before.length) ∧
    pc.toBitVec.toNat + bytes.length ≤ 2 ^ 47 ∧
    pc.toBitVec + BitVec.ofNat 64 bytes.length = next.toBitVec ∧
    (∀ j, Decodes (config.cfg.cpu j) bytes i) ∧
    (∀ r, Ordinary config r → subset r bytes (some i) = true) ∧ Means side ⟨pc, next⟩ d i

section
variable {ω : Type} {S : Setup Proc ω} {side : Side} {u : UserRegs} {v : View interface State}

theorem Here.fetches (reads : Reads f side S.code S.subset S.config) (here : Here S p u v)
    (machine : S.model.machine p = p.m) (start : side.starts p.m.pc) {d : Decoded} {next : Int64}
    (e : f.fetch p.m.pc = some (d, next)) : ∃ bytes i,
      Fetches S.subset S.config S.footprint (intRegs u) v bytes i next.toBitVec ∧
        Means side ⟨p.m.pc, next⟩ d i := by
  obtain ⟨bytes, i, ⟨g, member, before, after, split, address⟩, low, length, decodes, within, means⟩ :=
    reads _ _ _ start e
  have rip : u.rip = p.m.pc.toBitVec := machine ▸ here.rip
  refine ⟨bytes, i, ⟨?_, ?_, decodes, ?_, fun r o _ => within r o⟩, means⟩
  · have held := (split ▸ here.code g member).drop before.length
    rw [List.drop_left, ← address, ← rip] at held
    exact held.left
  · show u.rip.toNat + _ ≤ _
    rw [rip]
    exact low
  · show u.rip + _ = _
    rw [rip]
    exact length

/-- A conditional jump. -/
theorem lands_jcc {W : BitVec 64 → Prop} {q : Std.Rco Int64} {cc : Kraken.X64.CondCode}
    {distance : Int64} {k : MachineData} {post : Kraken.MachineState MachineData → Prop}
    (low : (q.upper + distance).toBitVec.toNat < 2 ^ 47)
    (a : post ⟨k, if cc.interp k.status then q.upper + distance else q.upper⟩) :
    Lands W q (.branch (.jcc (cond cc) .b64 distance.toBitVec)) (fun _ _ => False) k post := by
  intro s late r x h _
  have target : r.rip + distance.toBitVec = (q.upper + distance).toBitVec := by rw [h.rip]; rfl
  have holds : (cond cc).holds (intRegs r.user).flags = cc.interp k.status :=
    letI := noLabels; h.cond cc
  have run := WpEnv.Computes.jcc (s := s) (a := intRegs r.user) (x := x) (cond := cond cc)
    (offset := distance.toBitVec)
    (Q := fun b m => ∃ pc, post ⟨k, pc⟩ ∧ Rel s W k b m ∧ b.rip = pc.toBitVec)
    (by show (r.rip + _).toNat < _; rw [target]; exact low)
    (fun yes => ⟨q.upper + distance, by
      rw [holds] at yes
      rwa [if_pos yes] at a, ⟨h.rel.gpr, h.rel.flags, h.rel.mem⟩, target⟩)
    (fun no => ⟨q.upper, by
      rw [holds] at no
      rwa [if_neg (by rw [no]; exact Bool.false_ne_true)] at a, h.rel, h.rip⟩)
  refine (run r h.ord rfl).mono ?_
  rintro _ _ y ⟨saved, b, rfl, pc, ok, rel, rip⟩
  exact ⟨saved, rfl, _, pc, ok, rel, rip⟩

end

/-! ## The process on Rattle's Linux -/

/-- The surroundings of the process, and what the record of its input means there. -/
structure Around (ω : Type) where
  subset : InstrSet
  config : UserConfig
  footprint : Footprint
  scope : Scope
  world : World interface ω
  goal : TraceSpec interface
  thread : Nat
  code : List (Nat × List Byte)
  /-- For example, that the bytes in the record are those that the world handed over, that unused
  frames hold zeros, and that the kernel's state lets the calls to come pass. -/
  link : Option ConLecheX86.Start.Input → View interface State → Prop
  link_mem : ∀ {input v m}, link input v →
    (∀ a, (∀ kind la, v.kernel.space.lookup kind la ≠ some a) → m.get a = v.mem.get a) →
    link input { v with mem := m }

variable {ω : Type} {side : Side}

def Around.setup (A : Around ω) (f : Doppio.File) (args : List (List UInt8)) (p0 : Proc)
    (side : Side) : Setup Proc ω where
  model := doppio f args p0 side
  subset := A.subset
  config := A.config
  footprint := A.footprint
  scope := A.scope
  world := A.world
  goal := A.goal
  thread := A.thread
  own x := Writable p0 x.toNat
  code := A.code
  link p := A.link p.input
  link_put := A.link_mem

/-- **Rattle's Linux answers the call `c` only as Doppio's contract admits**: when the process makes
the call in a state from which the contract's outcomes all satisfy `mid`, Rattle's kernel comes back
in a state that agrees with one of them, or ends the process as the goal accepts. -/
def Answers (A : Around ω) (f : Doppio.File) (args : List (List UInt8)) (p0 : Proc) (side : Side)
    (c : OsCall) : Prop :=
  ∀ (p : Proc) (u : UserRegs) (v : View interface State) (next : Int64) (mid : Proc → Prop),
    f.fetch p.m.pc = some (.syscall, next) → p.m.data.regs.rax.toNat = sysNumber c →
    kernelTouch f args p0 c p.m.data → side.calls c p.m.data →
    kernel f.image c p.m.data p.input (fun answer memory input =>
      ∀ (rcx r11 : UInt64) (flags : StatusFlags) (vectors : Kraken.X64.RegZmms),
        mid ⟨⟨{ regs := { p.m.data.regs with rax := UInt64.ofBitVec answer, rcx := rcx, r11 := r11 },
                zmms := vectors, status := flags, df := p.m.data.df, dmem := memory }, next⟩, input⟩) →
    Here (A.setup f args p0 side) p u v →
    ∀ (w : UserRegs) (rcx r11 : U64), Plain w →
      intRegs w = { ((intRegs u).set .rcx rcx).set .r11 r11 with rip := next.toBitVec } →
      KernelProgWp A.footprint A.scope.linux A.world A.goal A.thread
        (fun w' v' => ∃ q, mid q ∧ Here (A.setup f args p0 side) q w' v')
        (syscall .any A.scope A.thread w) [] v

/-- **The words and the Lean statement differ.** Doppio's text on `Safety` says that `madvise` names only memory that
the process mapped itself. The Lean statement (`Own`) says less: the bytes were not mapped at the start. So the statement
also allows a call that names memory that was never mapped. Doppio's proof has the stronger fact (`CallFacts`). -/
theorem madvise_unmapped {t : MachineData} {input : Option ConLecheX86.Start.Input}
    (advice : t.regs.rdx.toBitVec = 4#64)
    (never : ∀ i < ConLecheX86.Start.pageUp t.regs.rsi.toNat,
      t.regs.rdi.toBitVec + BitVec.ofNat 64 i ∉ p0.m.data.dmem) :
    kernelTouch f args p0 .madvise t ∧ kernel f.image .madvise t input fun _ _ _ => True := by
  refine ⟨fun i small => ?_, .inr ⟨advice, fun _ _ _ => trivial⟩⟩
  show BitVec.ofNat 64 (BitVec.toNat _) ∉ _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact never i small

/-- `exit_group` never comes back, in either model. What it does is in `exits_accepted`. -/
theorem answers_exit {A : Around ω} : Answers A f args p0 side .exit :=
  fun _ _ _ _ _ _ _ _ _ impossible => impossible.elim

theorem doppio_moves {A : Around ω} (reads : Reads f side A.code A.subset A.config)
    (answers : ∀ c, Answers A f args p0 side c) {p : Proc} {mid : Proc → Prop} {u : UserRegs}
    {v : View interface State} (step : (doppio f args p0 side).step p mid)
    (here : Here (A.setup f args p0 side) p u v) : Moves (A.setup f args p0 side) p mid u v := by
  have ⟨safe, start, meets, calls⟩ := step
  have back := fun d next e => here.fetches (S := A.setup f args p0 side) reads rfl start (d := d) (next := next) e
  unfold stepSafe at safe
  cases e : f.fetch p.m.pc with
  | none => simp only [e] at safe
  | some dn =>
    obtain ⟨d, next⟩ := dn
    obtain ⟨bytes, i, fetches, means⟩ := back d next e
    cases d with
    | syscall =>
      simp only [e] at safe
      obtain ⟨touch, c, number, k⟩ := safe
      have : i = .far .syscall := means
      subst this
      exact .call fetches fun w rcx r11 plain entry =>
        answers c p u v next mid e number (touch c number) (calls e number) k here w rcx r11 plain entry
    | jcc cc distance =>
      simp only [e] at safe
      have ⟨same, low⟩ := means
      subst same
      exact .instruction fetches (lands_jcc (q := ⟨p.m.pc, next⟩) low safe) nofun nofun
    | instr i' =>
      simp only [e] at safe
      cases i' with
      | avx => exact False.elim means
      | regular size w op =>
        cases size with
        | W64 =>
          letI := noLabels
          have fits := meets e
          have covers : CoversWhen (side.fits ⟨p.m.pc, next⟩ op) ⟨p.m.pc, next⟩ op i := means
          have run : V2.AllP (Readable f args p0) (Writable p0) (fun _ => True)
              (fun m => mid ⟨m, p.input⟩) (outcomes op ⟨p.m.pc, next⟩ p.m.data) := safe.2
          refine .instruction fetches (covers.lands fits (allows_of_allP run)) ?_ ?_
          · exact fun _ _ left => left.df
          · intro status left
            refine ⟨?_, start, fun {w' op' next'} e' => ?_, fun e' => ?_⟩
            · show stepSafe f args p0 ⟨⟨{ p.m.data with status }, p.m.pc⟩, p.input⟩ mid
              unfold stepSafe
              simp only [e]
              refine ⟨trivial, ?_⟩
              have same := outcomes_again (k := p.m.data) (p := ⟨p.m.pc, next⟩) left
              exact cast (congrArg (V2.AllP _ _ _ _) same.symm) run
            · exact side.again (meets e')
            · exact absurd (e.symm.trans e') nofun
        | _ => exact False.elim means

/-- **`exit_group`**: the model of the process stops at it, and Rattle's Linux ends the process with
the same status. -/
theorem exits_accepted {A : Around ω} (reads : Reads f side A.code A.subset A.config) {p : Proc}
    {status : Nat} {u : UserRegs} {v : View interface State} (exits : Exits f p status)
    (start : side.starts p.m.pc) (accepted : A.goal.post v.trace (.exited (BitVec.ofNat 8 status)))
    (here : Here (A.setup f args p0 side) p u v) : AtExit (A.setup f args p0 side) u v := by
  obtain ⟨⟨next, e⟩, number, rfl⟩ := exits
  obtain ⟨bytes, i, fetches, means⟩ := here.fetches (S := A.setup f args p0 side) reads rfl start e
  have : i = .far .syscall := means
  subst this
  have rax : u.gpr.get .rax = p.m.data.regs.rax.toBitVec := here.gpr .rax
  have rdi : u.gpr.get .rdi = p.m.data.regs.rdi.toBitVec := here.gpr .rdi
  refine ⟨⟨_, _, fetches⟩, ?_, ?_⟩
  · rw [rax]
    exact BitVec.eq_of_toNat_eq number
  · have low : (u.gpr.get .rdi).slice 0 8 = BitVec.ofNat 8 (p.m.data.regs.rdi.toNat % 256) := by
      rw [rdi]
      refine BitVec.eq_of_toNat_eq ?_
      simp [Bits.slice, Bits.zext]
    rw [low]
    exact accepted

/-- **Doppio's two theorems, on Rattle's model of Linux.** Take a program file `f` with Doppio's
`Safety` and `Soundness` (their conclusions are the hypotheses `safe` and `sound`; `safe` also says
that the side conditions of the instructions hold along the run), and a one-thread process of
Rattle's model that agrees with an entry state `p0`. Given `Reads` and `Answers`, every state that Rattle's model reaches is modelled, and the process
ends only with a status that the goal accepts. If system calls surely answer, it does end. -/
theorem doppio_carried {A : Around ω} {P : Proc → Nat → Prop}
    (safe : Eventually (doppio f args p0 side).step
      (fun q => side.starts q.m.pc ∧ ∃ status, Exits f q status) p0)
    (sound : Eventually (Doppio.step f) (fun q => ∃ status, Exits f q status ∧ P q status) p0)
    -- What is left to prove.
    (reads : Reads f side A.code A.subset A.config)
    (answers : ∀ c, Answers A f args p0 side c)
    -- How the goal reads the end of the run.
    (accepts : ∀ q status u v, P q status → Here (A.setup f args p0 side) q u v →
      A.goal.post v.trace (.exited (BitVec.ofNat 8 status)))
    -- The process of Rattle's model.
    (valid : A.footprint.Valid) (quiet : A.world.Passive)
    {c : Closed interface State ω} {u : UserRegs} {v : View interface State}
    (alone : Alone A.footprint c A.thread v) (ready : c.threads.get A.thread = .ready u)
    (here : Here (A.setup f args p0 side) p0 u v)
    (allowed : A.goal.allowed v.trace) (reached : A.world.Reachable c.trace c.world) :
    Always (isaWithin A.subset) A.config A.scope.linux A.world c (fun _ => A.goal.allowed) ∧
      Partial (isaWithin A.subset) A.config A.scope.linux A.world c (fun _ => A.goal.post) ∧
      (¬ A.goal.mayWait →
        Total (isaWithin A.subset) A.config A.scope.linux A.world c fun _ => A.goal.post) := by
  refine carried (S := A.setup f args p0 side) (safe_and_sound safe sound) valid quiet
    (fun p mid u v step here => doppio_moves reads answers step here) ?_ alone ready here allowed
    reached
  rintro q u v ⟨start, status, exits, holds⟩ here
  exact exits_accepted reads exits start (accepts q status u v holds here) here

end Agree
