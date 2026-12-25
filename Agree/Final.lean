module

public import Agree.Calls
public import Agree.ProcessEntry
public import Agree.ProcessMmap
public import Agree.ProcessOpenat
public import Agree.ProcessRead
public import Agree.ProcessWrite
public import X86User.Correct
public import X86User.Proofs.Load
public import X86User.Proofs.ValidHost

/-!
# Doppio's binary on Rattle's model of Linux

`doppio_on_linux` puts everything together: Rattle's `execve` makes a process from the bytes of Doppio's binary
(`doppioFile`) and a command line. Whatever this process does in Rattle's model, on any processor with CMOV, is
modelled, and it exits with status 0 only if the bytes that `read` handed over are a file that Doppio's theorem accepts.
No signal but SIGPIPE and SIGXFSZ ends it (`doppio_never_crashes`). `doppio_correct` says the same with Rattle's own
`Correct`, where calls surely answer.

What is assumed: Doppio's own theorems about its binary (`DoppioProved`), how the process is launched and what the world
does (`Conditions`). `conditions_exist` shows that `Conditions` can be met.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux
open Doppio (binary Entry Soundness Layer)
open ConLecheX86.Check (Strong.TwoStepStatementOf)
open Agree.Along (Forms)

universe w
variable {ω : Type} {h : Host} {launch : Launch} {W : World interface ω} {waits : Prop} {scope : Scope}

/-! ## What is assumed -/

/-- **What Doppio proves of its binary.** `sound` is its main theorem. `twoStep` is the theorem about the checker's text
from which Doppio derives both `Soundness` and `Safety`; `layer` says where the binary holds this text (`code`, `ro`).
In Doppio they are `sound`, `version37_two_step_own` and `binaryLayer`. `forms` is no theorem of Doppio: it is our own
check of the syntax of the checker's text, which the kernel of Lean can run (`checker_forms` in
`Agree/Along/Binary.lean`). -/
structure DoppioProved (code ro : Kraken.X64.Program) : Prop where
  sound : ∃ digest, Soundness.{w} binary digest
  twoStep : Strong.TwoStepStatementOf code ro
  layer : ∃ Λ : Layer binary code ro, Λ.labels = Doppio.Bytes.Binary.labels
  forms : Forms code
  /-- Lean itself is a 64-bit build. -/
  sixtyFour : System.Platform.numBits = 64

/-- **What is assumed of the launch and the world.** -/
structure Conditions (h : Host) (launch : Launch) (W : World interface ω) (waits : Prop) : Prop where
  /-- Every processor has CMOV. Rattle asks this of any processor that runs Linux (`cmov_of_valid`). -/
  cmov : h.config.Supports [.cmov]
  /-- The seccomp filter, if there is one, lets the six calls of the process pass. -/
  passes : ∀ c ∈ Sysno.exit_group :: doppioCalls, launch.seccomp.Passes c
  /-- Standard output and standard error are open. -/
  output : 1 ∈ launch.descriptors ∧ 2 ∈ launch.descriptors
  /-- The 8 bytes below the first stack pointer are mapped. This is so if the stack limit is at least 8 MiB and the
  command line and the environment have at most 15,000 strings together (`room_of_few`). -/
  room : 8 ≤ launch.stackBytes
  /-- Three optional promises of Rattle about descriptors and users are not used. Without them the model allows more. -/
  loose : launch.lowestFds = false ∧ launch.fdLimit = none ∧ launch.keepsIds = false
  /-- The world does not act on the process, and answers its calls. Nothing is assumed of the bytes it gives. `waits`
  says whether the process may wait forever for an answer. -/
  honest : Honest W 0 launch.descriptors waits

/-! ## The theorem -/

/-- **How the process may end.** It never becomes another program.

* By an exit. If the status is 0, exactly one `openat` succeeded, of a file that the command line names, and Doppio's
  `Soundness` holds of the bytes that the replies to `read` on its descriptor delivered, in order (`handed`, `Checked`):
  con-leche accepts the declarations in them, and they have a model in every set theory.
* By SIGPIPE or SIGXFSZ, if the last event is a reply that brought this signal: SIGXFSZ with `openat`, either with
  `write` (`Brings`).

The name in the request and the one in the command line are compared after a cut at 4096 bytes (`PATH_MAX`), as Rattle's
requests show no more of a name. -/
abbrev MayEnd (launch : Launch) (trace : List (Event interface)) (status : ExitStatus) : Prop :=
  (goal.{w} (arguments launch) True).post trace status

/-- **Doppio's guarantee on Rattle's model of Linux.** Take any process that `execve` makes from Doppio's binary. -/
theorem doppio_on_linux {code ro : Kraken.X64.Program} (doppio : DoppioProved.{w} code ro)
    (ready : Conditions h launch W waits) {s : Closed interface State ω} (start : Start h W doppioFile launch s) :
    -- Every state that it reaches is one that the model describes.
    Defined x86Isa h.config (kernel .any scope) W s ∧
    -- It ends only as `MayEnd` says.
    Partial x86Isa h.config (kernel .any scope) W s (fun _ => MayEnd.{w} launch) ∧
    -- If its calls surely answer, it ends.
    (¬ waits → Total x86Isa h.config (kernel .any scope) W s fun _ => MayEnd.{w} launch) := by
  obtain ⟨s, world, trace⟩ := s
  obtain ⟨⟨x, l, rfl, well⟩, initial, rfl⟩ := start
  have ⟨digest, sound⟩ := doppio.sound
  have ⟨Λ, names⟩ := doppio.layer
  have entry := start_entry l ready.room
  have carried := doppio_carried (side := side CallFacts)
    (A := surroundings.{w} (startBase l well ready.output) (arguments launch) waits Agree.code (fun _ _ _ => true)
      h.config scope W)
    (Along.binary_safe_facts Λ names doppio.forms doppio.sixtyFour doppio.twoStep entry)
    (sound_ends sound entry) (reads ready.cmov)
    (fun c => match c with
      | .openat => answers_openat ready.honest
      | .read => answers_read ready.honest
      | .mmap => answers_mmap
      | .madvise => answers_madvise fun _ => id
      | .write => answers_write ready.honest fun _ => id
      | .exit => answers_exit)
    (fun q status u v sound here => goal_accepts sound here.link)
    rights_valid ready.honest.passive
    (c := ⟨x.machine h.boot launch, world, []⟩) (v := ⟨x.state h.boot launch, x.contents, []⟩)
    (alone_start _ _) rfl
    (start_here l well ready.output ready.room ready.passes ready.loose waits _ _ scope W _) trivial
    ⟨_, _, initial, .start⟩
  exact ⟨carried.2.1.1, carried.2⟩

/-- **Status 0 means that the file has a model**, spelled out: `i` is the file that the command line names, with the
bytes that the replies in the trace handed over. -/
theorem doppio_accepts {code ro : Kraken.X64.Program} (doppio : DoppioProved.{w} code ro)
    (ready : Conditions h launch W waits) {s t : Closed interface State ω}
    (start : Start h W doppioFile launch s)
    (reached : Reachable x86Isa h.config (kernel .any scope) W s t) (zero : t.status = some (.exited 0#8)) :
    ∃ i, handed t.trace = some (shown i) ∧ Checked.{w} (arguments launch) i :=
  (doppio_on_linux doppio ready start).2.1.2 t _ reached zero rfl

/-- **It never crashes.** SIGPIPE and SIGXFSZ, which a reply of the world may bring, are the only signals that ever end
the process. So it never ends by SIGSEGV, SIGILL, SIGBUS, SIGFPE or any other. -/
theorem doppio_never_crashes {code ro : Kraken.X64.Program} (doppio : DoppioProved.{w} code ro)
    (ready : Conditions h launch W waits) {s t : Closed interface State ω}
    (start : Start h W doppioFile launch s)
    (reached : Reachable x86Isa h.config (kernel .any scope) W s t) {signal : Signo}
    (killed : t.status = some (.killed signal)) : signal = SIGPIPE ∨ signal = SIGXFSZ := by
  have ⟨e, _, brings⟩ := (doppio_on_linux doppio ready start).2.1.2 t _ reached killed
  unfold Brings at brings
  split at brings
  · exact .inr brings.2
  · exact brings.2
  · exact brings.elim

/-! ## Such processes exist -/

/-- Rattle's `execve` can start Doppio's binary with every launch that Rattle covers. -/
theorem doppio_starts (settings : h.settings.valid) (valid : launch.valid) {id : U64} {first : ω}
    (task : isTaskId id) (initial : W.Initial id first) : ∃ s, Start h W doppioFile launch s := by
  have ok : loadable doppioFile launch = true := by
    rw [loadable, doppio_parsed, valid]
    rfl
  exact (startExists _ _ _ _ _ id first settings ok task initial).imp fun _ => And.left

/-- **The theorem as Rattle states such claims** (`Correct`), for a world that surely answers. -/
theorem doppio_correct {code ro : Kraken.X64.Program} (doppio : DoppioProved.{w} code ro)
    (ready : Conditions h launch W False) (settings : h.settings.valid) (valid : launch.valid)
    (initial : ∃ id first, isTaskId id ∧ W.Initial id first) :
    Correct x86Isa h .any scope W doppioFile launch fun _ => MayEnd.{w} launch :=
  have ⟨_, _, task, initial⟩ := initial
  ⟨doppio_starts settings valid task initial, fun _ start => (doppio_on_linux doppio ready start).2.2 id⟩

/-- The command line `doppio leap`, with a stack limit of 8 MiB and no filter. -/
def exampleLaunch : Launch where
  path := [0x64#8, 0x6f#8, 0x70#8, 0x70#8, 0x69#8, 0x6f#8]
  args := [[0x64#8, 0x6f#8, 0x70#8, 0x70#8, 0x69#8, 0x6f#8], [0x6c#8, 0x65#8, 0x61#8, 0x70#8]]
  env := []
  stackLimit := STK_LIM
  auxv := []
  blocked := 0#64
  ignored := 0#64
  seccomp _ _ := none
  interpreter := ⟨0, fun _ => 0#8⟩
  fixedLayout := false
  descriptors := [0, 1, 2]
  lowestFds := false
  fdLimit := none
  refusals := []
  keepsIds := false

/-- **All conditions can be met at once**, on a machine that Rattle calls valid, in a world that surely answers. -/
theorem conditions_exist (e : Evidence) : ∃ (h : Host) (W : World interface Unit), h.Valid e ∧
    Conditions h exampleLaunch W False ∧ h.settings.valid ∧ exampleLaunch.valid ∧
    ∃ id first, isTaskId id ∧ W.Initial id first := by
  have ⟨usual, exist⟩ := validHostExists 7 e (by decide)
  have ⟨h, _, same, valid, _⟩ := exist _ usual
  have honest : Honest (.ofReplies () (fun _ _ q a _ => Shaped [0, 1, 2] q a) fun _ => true : World interface Unit)
      0 [0, 1, 2] False := by
    refine ⟨⟨fun _ _ _ _ => id, nofun⟩, fun _ _ _ _ _ => ⟨rfl, .inr rfl⟩, fun _ _ _ _ asks _ => ?_⟩
    cases asks with
    | openat => exact ⟨⟨negErrno 2, [], none⟩, (), ⟨rfl, .inl rfl⟩, rfl, .inl rfl⟩
    | read => exact ⟨⟨negErrno 5, [[]], none⟩, (), ⟨[], rfl, Nat.zero_le _, .inl rfl⟩,
        [], rfl, Nat.zero_le _, .inl rfl⟩
    | write => exact ⟨⟨negErrno 5, [], none⟩, (), ⟨rfl, .inl rfl⟩, rfl, .inl rfl⟩
  exact ⟨h, _, valid,
    ⟨cmov_of_valid valid.config, fun _ _ _ => rfl, by decide, by decide +kernel, ⟨rfl, rfl, rfl⟩, honest⟩,
    valid.settings, by decide +kernel, 1#64, (), by decide, rfl⟩

end Agree
