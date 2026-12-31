module

public import Agree.Process.Discard
public import Agree.Process.Space

/-!
# `madvise`

Doppio advises huge pages (advice 14), which changes nothing that the process sees, and gives pages
back (advice 4, `MADV_DONTNEED`). For the second, Rattle's kernel gives each page a new frame, which
holds zeros. The pages must be ones that `mmap` gave: `CallFacts` says that they are mapped, and
`kernelTouch` that they were not mapped at the start.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel pageUp ChangedIn Mapped)

/-! ## Following the code of `madvise`

After each step that ends the call, with an error or not, the same `R` holds. -/

theorem find_spec {test : Nat → Bool} : ∀ {count page : Nat},
    page ≤ findFrom test page count ∧ findFrom test page count ≤ page + count ∧
      (findFrom test page count < page + count → test (findFrom test page count) = true) ∧
      ∀ i, page ≤ i → i < findFrom test page count → test i = false
  | 0, page => ⟨Nat.le_refl _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun i low high =>
      absurd (Nat.lt_of_le_of_lt low high) (Nat.lt_irrefl _)⟩
  | count + 1, page => by
    unfold findFrom
    cases h : test page with
    | true =>
      simp only [ite_true]
      exact ⟨Nat.le_refl _, by omega, fun _ => h, fun i low high => by omega⟩
    | false =>
      have ⟨low, high, stops, before⟩ := find_spec (test := test) (count := count) (page := page + 1)
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨by omega, by omega, fun small => stops (by omega), fun i from_ below => ?_⟩
      by_cases e : i = page
      · exact e ▸ h
      · exact before i (by omega) below

theorem find_none {test : Nat → Bool} {p : PageRange} (none : ∀ i, p.contains i = true → test i = false) :
    p.find test = p.stop := by
  have ⟨low, high, stops, _⟩ := find_spec (test := test) (count := p.count) (page := p.first)
  refine Nat.le_antisymm high (Nat.not_lt.1 fun small => ?_)
  exact absurd ((none _ (contains_iff.2 ⟨low, small⟩)).symm.trans (stops small)) nofun

section
variable {ω : Type} {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {S : Scope} {v : View interface State} {R : View interface State → Prop}

variable (fp W goal i S R) in
/-- The code runs to the end, and `R` holds then, whether it fails or not. -/
abbrev Steps {α : Type} (c : M α) (v : View interface State) : Prop :=
  Runs fp W goal i S Undisturbed c v (fun _ y => R y) fun _ y => R y

theorem Runs.demanded {ok : Bool} {P : Unit → View interface State → Prop}
    {E : Errno → View interface State → Prop} {I : State → Prop} (holds : ok = true) (rest : P () v) :
    Runs fp W goal i S I (Linux.demand ok) v P E := by rw [holds]; exact rest

theorem steps_onPages {a size : U64} {c : PageRange → M Unit} (calm : Undisturbed v.kernel) (now : R v)
    (body : (v.kernel.clip (.of a size)).count ≠ 0 → misaligned a = false →
      Steps fp W goal i S R (c (v.kernel.clip (.of a size))) v) :
    Steps fp W goal i S R (onPages a size c) v := by
  refine Runs.failIf (fun _ => now) fun fine => ?_
  refine Runs.get calm ?_
  have last (y) (now : R y) : Steps fp W goal i S R
      (failIf ((v.kernel.clip (.of a size)).count != (PageRange.of a size).count) ENOMEM) y := by
    cases h : (v.kernel.clip (.of a size)).count != (PageRange.of a size).count <;> exact now
  refine Runs.when (fun some => ?_) fun _ => last v now
  refine Runs.bind (Runs.mono (fun _ y now => last y now) (fun _ _ now => now)
    (body (by simpa using some) (Bool.or_eq_false_iff.1 fine).1))

theorem steps_untilRefused {may must : PageTest} {c : PageRange → M Unit} {p : PageRange}
    (calm : Undisturbed v.kernel) (now : R v) (calms : ∀ y, R y → Undisturbed y.kernel)
    (mayNot : ∀ i, p.contains i = true → may v.kernel.mm i = false)
    (mustNot : ∀ i, p.contains i = true → must v.kernel.mm i = false)
    (body : ∀ first, p.contains first = true → v.kernel.surelyFree first = false →
      (∀ i, p.first ≤ i → i < first → v.kernel.surelyFree i = true) →
      (PageRange.span first p.stop).valid = true ∧
        Steps fp W goal i S R (c (.span first p.stop)) v) :
    Steps fp W goal i S R (untilRefused may must c p) v := by
  have stop (n) : min ((p.drop n).find (may v.kernel.mm)) (p.find (must v.kernel.mm)) = p.stop ∨
      0 < n := by
    cases n with
    | succ n => exact .inr (Nat.succ_pos n)
    | zero =>
      have : (p.drop 0).find (may v.kernel.mm) = p.stop := find_none mayNot
      exact .inl (by rw [this, find_none mustNot, Nat.min_self])
  have quiet : p.toList.any (may v.kernel.mm) = false :=
    List.any_eq_false.2 fun i member => by simp [mayNot i (mem_toList.1 member)]
  have last (y) (now : R y) : Steps fp W goal i S R ((failIf (p.stop != p.stop) EINVAL).bind fun _ =>
      failAtHole v.kernel.mm p p) y := by
    refine Runs.failIf (fun _ => now) fun _ => ?_
    unfold failAtHole
    cases p.toList.any fun page => (v.kernel.pages.get page).isNone with
    | false => exact now
    | true =>
      refine Runs.choose (c := .chance .countsAsMapped) (calms y now) fun answer _ => ?_
      cases h : p.toList.any v.kernel.surelyFree || !answer <;> exact now
  refine Runs.getMm calm (Runs.choose calm fun passed allowed => ?_)
  rw [quiet] at allowed
  have zero : passed = 0 := Nat.le_zero.1 (leb_iff.1 allowed)
  subst zero
  rw [(stop 0).resolve_right (Nat.lt_irrefl 0)]
  have ⟨low, high, stops, before⟩ := find_spec (test := (!v.kernel.surelyFree ·)) (count := p.count)
    (page := p.first)
  refine Runs.when (fun small => ?_) fun _ => last v now
  have small := ltb_iff.1 small
  have ⟨valid, steps⟩ := body _ (contains_iff.2 ⟨low, small⟩) (by simpa using stops small)
    fun i from_ below => by simpa using before i from_ below
  refine Runs.bind (Runs.demand valid (Runs.mono (fun _ y now => last y now) (fun _ _ now => now) steps))
end

/-! ## Advice 14: huge pages -/

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface} {S : Scope} {i j : Nat}
  {v y : View interface State}

/-- What a question to the allocator leaves as it was. -/
structure Slight (B : Base f p0) (input : Option Input) (v y : View interface State) : Prop where
  link : Linked B input y
  quiet : Quiet y.kernel B.thread
  pages : y.kernel.pages = v.kernel.pages
  mem : y.mem = v.mem

theorem Slight.calm (s : Slight B input v y) : Undisturbed y.kernel :=
  ⟨s.link.calm.2.2.2, s.link.calm.2.2.1⟩

/-- Handing over nothing changes only the record of the allocator and what is known of splits. -/
theorem handOver_nothing {cause : SyscallArgs} {p : PageRange} {t : Settlement} {x : MmState} :
    ∃ seam history, Runs.handOver (fun _ => .modify cause p) (fun _ x => x) t x =
      { x with stack.seam := seam, allocHistory := history } := by
  have lift : liftStack (AllocRequest.modify cause p).removed.contains x = x := by
    refine ite_eq_left (Bool.or_eq_true_iff.2 (.inl ?_))
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.2 fun yes => Nat.not_lt_zero _ (contains_iff.1 yes).2
  have given : (t.pages.map fun _ => liftStack (AllocRequest.modify cause p).removed.contains x).getD x
      = x := by
    cases t.pages
    · rfl
    · exact lift
  have e : Runs.handOver (fun _ => .modify cause p) (fun _ x => x) t x =
      { splitStack (AllocRequest.modify cause p).splits x with
        allocHistory := (.modify cause p, t.pages) :: x.allocHistory } := by
    unfold Runs.handOver
    simp only [given]
  exact ⟨_, _, e⟩

theorem Slight.ask (s : Slight B input v y) (told : ∀ trace, goal.allowed trace)
    {cause : SyscallArgs} {p : PageRange} {usual : Errno} {others : List Errno} :
    Steps fp W goal i S (Slight B input v)
      (grantOrFail .any (.modify cause p) usual others fun x => x) y := by
  refine Runs.allocate s.calm s.link.private'.1 told fun choice t z _ e => ?_
  have ⟨seam, history, same⟩ := handOver_nothing (cause := cause) (p := p) (t := t) (x := y.kernel.mm)
  have now : Slight B input v z := by
    subst e
    show Slight B input v { y with kernel := { y.kernel with mm := _ } }
    rw [same]
    exact ⟨{ s.link with }, { s.quiet with }, s.pages, s.mem⟩
  refine ⟨now.calm, fun _ _ => now, fun _ => now, fun error _ _ => ?_⟩
  refine ⟨now.link.noted rfl fun _ => rfl, now.quiet, now.pages, now.mem⟩

theorem huge_steps (s : Slight B input v y) (told : ∀ trace, goal.allowed trace)
    {cause : SyscallArgs} {a size : U64} :
    Steps fp W goal i S (Slight B input v) (madvise .any cause j a size 14#64) y := by
  show Steps fp W goal i S (Slight B input v) ((failIf (misaligned a) EINVAL).bind fun _ =>
    (grantOrFail .any (.modify cause nowhere) EINVAL [] fun x => x).bind fun _ =>
      onPages a size (untilRefused never never (setAdvice .any cause [EINVAL] fun x => x))) y
  refine Runs.failIf (fun _ => s) fun _ => ?_
  refine Runs.bind (Runs.mono (fun _ y s => ?_) (fun _ _ s => s) (s.ask told))
  refine steps_onPages s.calm s fun some _ => ?_
  refine steps_untilRefused s.calm s (fun _ s => s.calm) (fun _ _ => rfl) (fun _ _ => rfl)
    fun first inside used before => ⟨?_, ?_⟩
  · have low : 0 < first := by
      refine Nat.pos_of_ne_zero fun e => ?_
      subst e
      refine absurd (s.link.free (p := 0) ?_ (by decide)) (by simp [used])
      cases h : y.kernel.pages.get 0 with
      | none => rfl
      | some m => exact absurd (s.link.used _ m h).1 (Nat.lt_irrefl 0)
    have inside := contains_iff.1 inside
    have top : (y.kernel.clip (.of a size)).stop < maxPages := by
      have : y.kernel.spacePages ≤ maxPages := by
        unfold State.spacePages
        split <;> decide
      have : (y.kernel.clip (.of a size)).count ≤ y.kernel.spacePages - 1 -
        (y.kernel.clip (.of a size)).first := Nat.min_le_right _ _
      show (y.kernel.clip (.of a size)).first + (y.kernel.clip (.of a size)).count < _
      omega
    refine Bool.and_eq_true_iff.2 ⟨ltb_iff.2 low, ltb_iff.2 ?_⟩
    show first + (_ - first) < _
    have : first < (y.kernel.clip (.of a size)).stop := inside.2
    omega
  · refine Runs.getMm s.calm ?_
    exact s.ask told
end

/-! ## Advice 4: pages given back -/

/-- Both while pages are being given back and before, they are `discardable`. -/
theorem Bounded.discardable {b : Nat} {x : MmState} (l : Bounded b x) {p : PageRange}
    (above : ∀ i, p.contains i = true →
      ∃ m, x.pages.get i = some m ∧ b ≤ m.frame ∧ m.state ≠ .guarding) : x.discardable p = true := by
  refine List.all_eq_true.2 fun i member => ?_
  have ⟨m, mapped, high, free⟩ := above i (mem_toList.1 member)
  simp [mapped, free, (l.anonymous mapped high).1]

theorem twice_discardable {b : Nat} {x : MmState} (l : Bounded b x) {p : PageRange}
    (more : p.count ≠ 0) (grown : b ≤ x.nextFrame)
    (above : ∀ i, p.contains i = true → ∃ m, x.pages.get i = some m ∧ b ≤ m.frame ∧ m.state = .normal) :
    (startDiscard p (startDiscard p x)).discardable p = true := by
  have ⟨pages, ends, resident, e, got⟩ := startDiscard_eq l more fun i inside =>
    have ⟨m, mapped, high, _⟩ := above i inside
    ⟨m, mapped, high⟩
  have below (i) (inside : p.contains i = true) (n : Nat) (h : b ≤ n) : b ≤ n + i - p.first := by
    have := (contains_iff.1 inside).1
    omega
  have ⟨pages', ends', resident', e', got'⟩ := startDiscard_eq
    (l.renewed pages (x.nextFrame + p.count) ends resident) more fun i inside => by
      have ⟨m, mapped, _, _⟩ := above i inside
      exact ⟨_, (got i).trans (by rw [ite_eq_left inside, mapped]; rfl), below i inside _ grown⟩
  rw [e, e']
  refine ((l.renewed _ _ _ _).renewed _ _ _ _).discardable fun i inside => ?_
  have ⟨m, mapped, _, normal⟩ := above i inside
  have first : pages.get i = _ := (got i).trans (by rw [ite_eq_left inside, mapped])
  refine ⟨_, (got' i).trans (by rw [ite_eq_left inside]; exact congrArg _ first),
    below i inside (x.nextFrame + p.count) (Nat.le_add_right_of_le grown), ?_⟩
  obtain ⟨_, _, _, _, state⟩ := m
  cases (normal : state = .normal)
  exact nofun

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface} {S : Scope} {i j : Nat}
  {v : View interface State}

/-- The pages of the range were given back, or nothing has changed. -/
def GivenBack (B : Base f p0) (v : View interface State) (a : U64) (p : PageRange)
    (y : View interface State) : Prop :=
  y = v ∨ (y = discarded p v ∧ misaligned a = false ∧ p.count ≠ 0 ∧ Given B v.kernel p)

theorem dontneed_steps (l : Linked B input v) (quiet : Quiet v.kernel B.thread) {cause : SyscallArgs} {a size : U64}
    (given : Given B v.kernel (v.kernel.clip (.of a size))) :
    Steps fp W goal i S (GivenBack B v a (v.kernel.clip (.of a size)))
      (madvise .any cause j a size 4#64) v := by
  generalize e : v.kernel.clip (.of a size) = p at given
  have calm : Undisturbed v.kernel := ⟨l.calm.2.2.2, l.calm.2.2.1⟩
  show Steps fp W goal i S _ ((failIf (misaligned a) EINVAL).bind fun _ =>
    onPages a size (madviseDontneed false)) v
  refine Runs.failIf (fun _ => .inl rfl) fun _ => ?_
  refine steps_onPages calm (.inl rfl) fun more fine => ?_
  rw [e] at more ⊢
  have files : v.kernel.mm.files = [] := l.private'.1
  have above (i) (inside : p.contains i = true) :
      ∃ m, v.kernel.pages.get i = some m ∧ B.frames ≤ m.frame ∧ m.state = .normal :=
    have ⟨_, m, mapped, new⟩ := given i inside
    ⟨m, mapped, new.2, congrArg UserPage.state new.1⟩
  have spared : p.disjoint v.kernel.vdso = true := by
    refine leb_iff.2 (Nat.not_lt.1 fun meet => ?_)
    have old : v.kernel.vdso.contains (max p.first v.kernel.vdso.first) = true :=
      contains_iff.2 (by unfold PageRange.stop at meet; omega)
    have inside : p.contains (max p.first v.kernel.vdso.first) = true :=
      contains_iff.2 (by unfold PageRange.stop at meet; omega)
    rw [l.places.2] at old inside
    have ⟨m, held⟩ := Option.isSome_iff_exists.1 (B.vdsoMapped _ old)
    exact absurd ((given _ inside).1.symm.trans held) nofun
  refine Runs.bind (Runs.get calm (Runs.demanded spared ?_))
  refine Runs.getMm calm (Runs.demand (l.bounded.discardable fun i inside =>
    have ⟨m, mapped, high, normal⟩ := above i inside
    ⟨m, mapped, high, normal ▸ nofun⟩) ?_)
  refine Runs.drain calm (Runs.choose (c := .chance .fails) calm fun fails _ => ?_)
  have none_ : (if fails = true then (v.kernel.mm.files.filter (v.kernel.stillMapsIn p)).filter
      (·.tracksFile) else []) = [] := by rw [files]; cases fails <;> rfl
  simp only [files, List.filter_nil, Bool.false_eq_true, ite_false]
  refine steps_untilRefused calm (.inl rfl) ?_ (fun i inside => ?_) (fun _ _ => rfl) ?_
  · rintro y (rfl | ⟨rfl, _, more, given⟩)
    · exact calm
    · have l := (l.discarded quiet more given).link
      exact ⟨l.calm.2.2.2, l.calm.2.2.1⟩
  · have ⟨m, mapped, _⟩ := above i inside
    simp [MmState.mayBeLocked, mapped, l.unlocked.2.1 i]
  · intro first inside used before
    have start : p.contains p.first = true := contains_iff.2 (by omega)
    have e : first = p.first := by
      have low := (contains_iff.1 inside).1
      refine Nat.le_antisymm (Nat.not_lt.1 fun late => ?_) low
      have ⟨m, mapped, _⟩ := above _ start
      have free := before p.first (Nat.le_refl _) late
      simp [MmState.surelyFree, MmState.surelyUnmapped, mapped] at free
    subst e
    have whole : PageRange.span p.first p.stop = p := by
      obtain ⟨first, count⟩ := p
      show PageRange.mk first (first + count - first) = _
      rw [Nat.add_sub_cancel_left]
    rw [whole]
    refine ⟨?_, ?_⟩
    · have ⟨m, mapped, _⟩ := above _ start
      have low := (l.used _ m mapped).1
      have ⟨m, mapped, _⟩ := above (p.first + p.count - 1) (contains_iff.2 (by omega))
      have high := (l.used _ m mapped).2.1
      refine Bool.and_eq_true_iff.2 ⟨ltb_iff.2 low, ltb_iff.2 ?_⟩
      show p.first + p.count < 2 ^ 44
      have : p.first + p.count - 1 + 1 < 2 ^ 35 := high
      omega
    · refine Runs.modifyMm calm (Runs.modifyMm calm (Runs.getModifyMm calm ?_))
      exact Runs.demanded (twice_discardable l.bounded more l.grown above)
        (.inr ⟨rfl, fine, more, given⟩)
end

/-! ## Doppio's `madvise` -/

theorem madvise_wp {ω : Type} {fp : Footprint} {W : World interface ω} {goal : TraceSpec interface}
    {i : Nat} {S : Scope} {u : UserRegs} {v : View interface State}
    {Q : UserRegs → View interface State → Prop} {R : View interface State → Prop} {a size kind : U64}
    (rdi : u.gpr.get .rdi = a) (rsi : u.gpr.get .rsi = size) (rdx : u.gpr.get .rdx = kind)
    (steps : ∀ cause, Steps fp W goal i S R (madvise .any cause i a size kind) v)
    (back : ∀ y, R y → Ready y.kernel i ∧ ∀ answer, Resumed Q (returned u answer) y) :
    KernelProgWp fp S.linux W goal i Q
      ((toWord (doSyscall .any S i u .madvise)).bind (syscallReturn i u)) [] v := by
  subst rdi rsi rdx
  refine Runs.wp (P := fun _ y => R y) (fun answer y now => finish_wp (back y now).1 rfl
    ((back y now).2 answer)) (Runs.changing (Runs.bind (steps _)))

section
variable {ω : Type} {f : Doppio.File} {p0 : Proc} {B : Base f p0} {args : List (List UInt8)}
  {waits : Prop} {code : List (Nat × List Byte)} {subset : InstrSet} {config : UserConfig}
  {scope : Scope} {W : World interface ω} {side : Side}
universe w

/-- **Rattle's Linux answers `madvise` as Doppio's contract admits.** -/
theorem answers_madvise (facts : ∀ t, side.calls .madvise t → CallFacts .madvise t) :
    Answers (surroundings.{w} B args waits code subset config scope W) f args p0 side .madvise := by
  intro p u v next mid _ number touch calls outcome here w rcx r11 plain entry
  have l : Linked B p.input v := here.link
  have quiet : Quiet v.kernel B.thread := here.quiet
  have ⟨held, rdi, rsi, rdx, _, _⟩ := here.arguments entry
  have facts := facts _ calls
  refine call_wp (c := .madvise) nofun number held l.passes ?_
  rcases outcome with ⟨is, outcome⟩ | ⟨is, outcome⟩
  · refine madvise_wp (R := Slight B p.input v) rdi rsi (rdx.trans is)
      (fun _ => huge_steps ⟨l, quiet, rfl, rfl⟩ fun _ => trivial) fun y s => ⟨s.link.ready s.quiet,
        fun answer => here.same plain entry (outcome answer) s.quiet s.pages s.mem s.link⟩
  have mapped := facts is
  have given := l.given mapped (fun x there => here.held there) touch
  refine madvise_wp (R := GivenBack B v _ _) rdi rsi (rdx.trans is)
    (fun _ => dontneed_steps l quiet given) ?_
  rintro y (rfl | ⟨rfl, fine, more, _⟩)
  · exact ⟨l.ready quiet, fun answer => here.same plain entry
      (outcome answer _ ⟨fun _ => .rfl, fun _ _ => rfl⟩) quiet rfl rfl l⟩
  have s := l.discarded quiet more given
  have ⟨memory, changed, zeros⟩ := changed_memory mapped (fun x there => (here.held there).1)
    fine (q := v.kernel.clip (.of p.m.data.regs.rdi.toBitVec p.m.data.regs.rsi.toBitVec)) rfl clip_count
  have ⟨e, space, footprint, rel⟩ := here.memory
  exact ⟨s.link.ready s.quiet, fun answer => here.back plain entry (outcome answer _ changed) s.quiet
    (s.apart l here.apart) (fun e' space' footprint' => s.memory l rel space footprint space'
      footprint' fun x _ => zeros x) (fun _ _ => rfl) s.link⟩
end

end Agree
