module

public import Agree.Process.Reply

/-!
# Following the code of a call that changes the address space

`mmap` and `madvise` ask the world nothing, but their code has many steps, and after each of them the kernel's state
must still be one that the program can live with. `Runs` is the rule for such code, with one lemma for each kind of
step.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel)

section
variable {ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {S : Scope}

/-! ## The rule -/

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
    simp only [KernelProg.bind, calm.1, calm.2, List.all_nil, demand, Bool.and_self, ite_true, pure]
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
        Bool.not_true, Linux.when, Bool.false_eq_true, ite_false]
      exact granted p pages
  | refuse error =>
    have pages := none_of error verdict
    rw [pages]
    exact ⟨rfl, told _, calm', refused error pages verdict⟩

end Runs

end

end Agree
