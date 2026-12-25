module

public import Agree.Shifts
public import Agree.Moves

/-!
# BSR, and where the two models differ

If the source of `bsr` is zero, Kraken's model leaves the destination alone. Rattle's model allows a
32-bit `bsr` to clear the upper half of the destination, as a footnote in Intel's manual (volume 2A,
BSF) says that some old processors do.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation Reg64)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop}

section
variable [Labels]

def bsrInstr (p : Std.Rco Int64) : {w : Width} → Kraken.X64.Reg w → RegOrMem w → Option Instr
  | .W32, .low g _, o => some (.bitOps (.scan .high .b32 (gpr g) (regMem p o)))
  | .W64, .low g _, o => some (.bitOps (.scan .high .b64 (gpr g) (regMem p o)))
  | _, _, _ => none

theorem get_flagsOf {t : StatusFlags} {df : Bool} {f : Flags}
    (same : ∀ g, (flagsOf t df).get g = f.get g) : t = statusOf f := by
  exact congr (congr (congr (congr (congr (congrArg StatusFlags.mk (same .cf)) (same .pf)) (same .af))
    (same .zf)) (same .sf)) (same .of)

theorem scan_writes {n : Nat} {v : Bits n} {old : Flags} {u : ChipResult} :
    Writes s old (setScanFlags u v) fun t => t.zf = (v.toNat == 0) := by
  rintro r x Q rfl K
  have keep {f : Flags} (df : f.df = r.flags.df) (zf : f.zf = (v.toNat == 0)) :
      Q () { r with flags := f } x := by
    have := K (statusOf f) zf
    rwa [show flagsOf (statusOf f) r.flags.df = f by rw [← df]; rfl] at this
  refine .bind (.done rfl (.bind (runs_quirk fun b => ?_)))
  cases b with
  | true =>
    exact runs_undefine (r := { r with flags := _ }) fun f df same => keep df (same .zf (by simp))
  | false =>
    refine .bind (Runs.shows fun b => ?_)
    cases b with
    | true => exact .done rfl (keep rfl rfl)
    | false =>
      refine .bind (.done rfl ?_)
      exact runs_undefine (r := { r with flags := _ }) fun f df same => keep df (same .zf (by simp))

theorem runs_index {z : Size} {g : Gpr} {v : Bits z.bits} {Q : Unit → Regs → InstrState → Prop}
    (zero : v.toNat = 0 →
      (z = .b32 → (s.config.cfg.profile .zeroScanClearsUpperHalf).admits true = false) ∧ Q () r x)
    (K : v.toNat ≠ 0 → s.Runs (writeGpr z g (Bits.ofNat z.bits (Nat.log2 v.toNat))) r x Q) :
    s.Runs (writeIndex .high z g v) r x Q := by
  refine .bind (.done rfl ?_)
  dsimp only
  split
  · rename_i e
    obtain ⟨never, stay⟩ := zero (eq_of_beq e)
    by_cases b32 : z = .b32
    · subst b32
      refine .bind ⟨trivial, fun b ok => ?_⟩
      cases b with
      | true => rw [never rfl] at ok; cases ok
      | false => exact .done rfl stay
    · rw [show (z == .b32) = false from beq_false_of_ne b32]
      exact .done rfl stay
  · rename_i e
    exact K fun h => e (beq_iff_eq.2 h)

theorem log2_clz {n : Nat} {v : BitVec n} (nonzero : v ≠ 0) (small : n < 2 ^ n) :
    BitVec.ofNat n (Nat.log2 v.toNat) = BitVec.ofNat n (n - 1) - v.clz := by
  have some : v.toNat ≠ 0 := fun e => nonzero (BitVec.eq_of_toNat_eq (by simpa using e))
  have clz : v.clz.toNat = n - 1 - Nat.log2 v.toNat := by
    rw [BitVec.toNat_clz, if_neg nonzero]; omega
  have low : Nat.log2 v.toNat < n := (Nat.log2_lt some).2 v.isLt
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_sub, clz, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (a := n - 1) (by omega)]
  rw [show 2 ^ n - (n - 1 - Nat.log2 v.toNat) + (n - 1) = Nat.log2 v.toNat + 2 ^ n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]


/-- The source is not zero, or all 64 bits of the destination are written. It is `False` for a 32-bit
source in memory, whatever that memory holds: `covers_bsr` leaves this form out, and Doppio's binary does
not have it. `covers_bsr_on` includes it. -/
def Scans (k : MachineData) : {w : Width} → RegOrMem w → Prop
  | .W32, .reg g => k.regs.get g ≠ 0
  | .W32, .mem _ => False
  | _, _ => True

/-- No 32-bit scan of zero clears the upper half of its destination on these processors. -/
def KeepsUpperHalf (h : UserConfig) : Prop :=
  (h.cfg.profile .zeroScanClearsUpperHalf).admits true = false

omit [Labels] in
/-- It holds for each processor that Rattle's model lists by name. -/
theorem keepsUpperHalf_of_measured {h : UserConfig} {family : Chip}
    (e : h.cfg.Exact (.measured family)) : KeepsUpperHalf h := by
  cases a : (h.cfg.profile .zeroScanClearsUpperHalf).admits true with
  | false => exact a
  | true =>
    exfalso
    obtain ⟨i, shows⟩ := e.least _ _ a
    have fits := e.valid.fits i
    simp only [CpuModel.fits, Bool.and_eq_true] at fits
    have chip := fits.1.1
    unfold CpuModel.profile Profile.seenOn at shows
    cases v : (h.cfg.cpu i).vendor <;> rw [v] at shows chip <;> revert shows chip <;>
      cases family <;> decide

/-- As `Covers`, on processors that satisfy `on`. -/
def CoversOn (on : UserConfig → Prop) (p : Std.Rco Int64) (op : Operation w) (i : Instr) : Prop :=
  ∀ (s : WpEnv) (late : Flags → Prop) (W : BitVec 64 → Prop) (post) (k : MachineData) (r : Regs)
    (x : InstrState), on s.config → At s late W p r x k r x → (∀ f, LeftBehind op r.flags f → late f) →
    Allows W post (outcomes op p k) →
    s.Runs i.dispatch r x fun _ r' y => Ends s W post r x r' y

theorem bsr_status {v : w.type} {g : Kraken.X64.Reg w} {n : w.type}
    (a : ∀ status : StatusFlags, post ⟨{ (if v == 0 then k else k.setReg g n) with
      status := { status with zf := v == 0 } }, p.upper⟩) (t : StatusFlags) (zf : t.zf = (v == 0)) :
    post ⟨{ (if v == 0 then k else k.setReg g n) with status := t }, p.upper⟩ := by
  obtain ⟨cf, pf, af, zf, sf, of⟩ := t
  cases zf
  exact a ⟨cf, pf, af, false, sf, of⟩

theorem At.bsr {late : Flags → Prop} (h : At s late W p r x k r x) {g : Kraken.X64.Reg w}
    {o : RegOrMem w} {i : Instr} (t : bsrInstr p g o = some i) (ok : Fine o)
    (safe : Scans k o ∨ KeepsUpperHalf s.config) (a : Allows W post (outcomes (.bsr g o) p k)) :
    s.Runs i.dispatch r x fun _ r' y => Ends s W post r x r' y := by
  replace a : Allows W post (o.interp k p fun v k => .undefined fun (status : StatusFlags) =>
    .done ⟨{ (if v == 0 then k else k.setReg g (BitVec.ofNat w.bits (w.bits - 1) - v.clz)) with
      status := { status with zf := v == 0 } }, p.upper⟩) := a
  cases g with
  | ah | bh | ch | dh => cases t
  | low g w =>
  cases w with
  | W8 | W16 => cases t
  | W32 =>
    cases t
    have rest {v : BitVec 32} {y} (h : At s late W p r x k r y)
        (a : ∀ status : StatusFlags, post ⟨{ (if v == 0 then k else
          k.setReg (.low g .W32) (BitVec.ofNat 32 31 - v.clz)) with
            status := { status with zf := v == 0 } }, p.upper⟩)
        (keeps : v = 0 → KeepsUpperHalf s.config) :
        s.Runs (do writeIndex .high .b32 (gpr g) (v : Bits Size.b32.bits); setScanFlags .bsr v) r y
          fun _ r' y => Ends s W post r x r' y := by
      refine .bind (runs_index (z := .b32) (fun zero => ?_) fun pos => ?_)
      · have none : v = 0 := BitVec.eq_of_toNat_eq zero
        refine ⟨fun _ => keeps none, h.finish scan_writes fun t zf => ?_⟩
        have all : (v == 0) = true := beq_iff_eq.2 none
        have := bsr_status (g := .low g .W32) a t (zf.trans ((beq_iff_eq.2 zero).trans all.symm))
        rwa [all] at this
      · have some : v ≠ 0 := fun e => pos (by rw [e]; rfl)
        refine h.writeReg (.low g .W32) (BitVec.ofNat 32 (Nat.log2 v.toNat)) fun r' h' => ?_
        refine h'.finish scan_writes fun t zf => ?_
        have none : (v == 0) = false := beq_false_of_ne some
        have := bsr_status (g := .low g .W32) a t (zf.trans ((beq_false_of_ne pos).trans none.symm))
        rwa [none, ← log2_clz some (by decide)] at this
    cases o with
    | reg g' =>
      exact .bind (.done rfl (.bind (h.readReg g' (rest h a fun zero =>
        safe.resolve_left fun other => other zero))))
    | mem e =>
      refine .bind (.done rfl (.bind (h.read (o := .mem e) ok a fun v y h a => ?_)))
      exact rest (v := v) h a fun _ => safe.resolve_left id
  | W64 =>
    cases t
    refine .bind (.done rfl (.bind (h.read ok a fun v y h a => ?_)))
    refine .bind (runs_index (fun zero => ⟨nofun, ?_⟩) fun pos => ?_)
    · refine h.finish scan_writes fun t zf => ?_
      have all : (v == 0) = true := beq_iff_eq.2 (BitVec.eq_of_toNat_eq zero)
      have := bsr_status a t (zf.trans ((beq_iff_eq.2 zero).trans all.symm))
      rwa [all] at this
    · have some : v ≠ 0 := fun e => pos (by rw [e]; rfl)
      refine h.writeReg (.low g .W64) (BitVec.ofNat 64 (Nat.log2 v.toNat)) fun r' h' => ?_
      refine h'.finish scan_writes fun t zf => ?_
      have none : (v == 0) = false := beq_false_of_ne some
      have := bsr_status a t (zf.trans ((beq_false_of_ne pos).trans none.symm))
      rwa [none, ← log2_clz some (by decide)] at this

theorem covers_bsr {g : Kraken.X64.Reg w} {o : RegOrMem w} {i : Instr} (t : bsrInstr p g o = some i)
    (ok : Fine o) : CoversWhen (Scans · o) p (.bsr g o) i :=
  fun _ _ _ _ _ _ _ pre h _ a => h.bsr t ok (.inl pre) a

/-- **On a processor that keeps the upper half, `bsr` needs no condition on its source**, and the source
may be 32 bits in memory. -/
theorem covers_bsr_on {g : Kraken.X64.Reg w} {o : RegOrMem w} {i : Instr}
    (t : bsrInstr p g o = some i) (ok : Fine o) : CoversOn KeepsUpperHalf p (.bsr g o) i :=
  fun _ _ _ _ _ _ _ keeps h _ a => h.bsr t ok (.inr keeps) a

end

/-! ## The difference -/

/-- A path through a tree that asks only for choices, and that the profile admits. -/
inductive Reaches (s : WpEnv) {α : Type} (a : α) : Prog α → Prop
  | ret : Reaches s a (.ret a)
  | any {n v k} (le : v ≤ n) (h : Reaches s a (k v)) : Reaches s a (.ask (.any n) k)
  | choice {d b k} (ok : (s.config.cfg.profile d).admits b) (h : Reaches s a (k b)) :
      Reaches s a (.ask (.choice d) k)

theorem Reaches.bind {α β : Type} {a : α} {b : β} {t : Prog α} {g : α → Prog β}
    (h : Reaches s a t) (h' : Reaches s b (g a)) : Reaches s b (t.bind g) := by
  induction h with
  | ret => exact h'
  | any le _ ih => exact .any le ih
  | choice ok _ ih => exact .choice ok ih

theorem Reaches.wp {α : Type} {a : α} {Q : α → InstrState → Prop} {t : Prog α}
    (h : Reaches s a t) (w : s.Wp t x Q) : Q a x := by
  induction h with
  | ret => exact w
  | any le _ ih => exact ih (w.2 _ le)
  | choice ok _ ih => exact ih (w.2 _ ok)

/-- `m` may return `a` and leave the registers `r'`. -/
abbrev May {α : Type} (s : WpEnv) (m : Sem α) (r : Regs) (a : α) (r' : Regs) : Prop :=
  Reaches s (a, r') (m s.env r)

theorem May.bind {α β : Type} {m : Sem α} {g : α → Sem β} {a : α} {b : β} {r₁ r₂ : Regs}
    (h : May s m r a r₁) (h' : May s (g a) r₁ b r₂) : May s (m >>= g) r b r₂ :=
  Reaches.bind h h'

theorem may_shows (d : Choice) : ∃ b, May s (Sem.shows d) r b r := by
  have : ∃ b, (s.config.cfg.profile d).admits b := by
    cases s.config.cfg.profile d
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨true, rfl⟩
  exact this.imp fun _ ok => .choice ok .ret

theorem may_quirk (q : Quirk) : ∃ b, May s (Sem.quirk q) r b r := by
  cases e : q.liftedBy with
  | none => exact ⟨_, .bind .ret (by dsimp only; rw [e]; exact .ret)⟩
  | some d =>
    have ⟨b, h⟩ := may_shows (s := s) (r := r) d
    exact ⟨_, .bind .ret (by dsimp only; rw [e]; exact .bind h .ret)⟩

theorem may_undefine {u : ChipResult} {n : Nat} {operands : List (Bits n)} {free : List Flag} :
    ∃ f, May s (Sem.undefine u operands free) r () { r with flags := f } := by
  have ⟨b, h⟩ := may_shows (s := s) (r := r) (.free u)
  have loop {g : Flag → Sem Unit} (one : ∀ a r, ∃ f, May s (g a) r () { r with flags := f }) :
      ∀ (free : List Flag) (r : Regs), ∃ f, May s (Sem.forM g free) r () { r with flags := f } := by
    intro free
    induction free with
    | nil => exact fun r => ⟨r.flags, .ret⟩
    | cons a free ih =>
      intro r
      have ⟨f, h⟩ := one a r
      have ⟨f', h'⟩ := ih { r with flags := f }
      exact ⟨f', .bind h h'⟩
  cases b with
  | true =>
    have ⟨f, h'⟩ := loop (g := fun flag => do Sem.setFlag flag (← Sem.anyBool))
      (fun a r => ⟨_, .bind (.any (Nat.zero_le _) .ret) .ret⟩) free r
    exact ⟨f, .bind h h'⟩
  | false =>
    have own (own : Flags) := loop (g := fun flag => Sem.setFlag flag (own.get flag))
      (fun a r => ⟨_, .ret⟩) free r
    exact ⟨_, .bind h (.bind .ret (.bind .ret (own _).choose_spec))⟩

theorem may_scan {n : Nat} {u : ChipResult} {v : Bits n} :
    ∃ f, May s (setScanFlags u v) r () { r with flags := f } := by
  have set {g b} (r : Regs) : ∃ f, May s (Sem.setFlag g b) r () { r with flags := f } := ⟨_, .ret⟩
  have ⟨f₁, h₁⟩ := set (g := .zf) (b := v.toNat == 0) r
  have ⟨b, h₂⟩ := may_quirk (s := s) (r := { r with flags := f₁ }) .scanFreesFlags
  cases b with
  | true =>
    have ⟨f, h₃⟩ := may_undefine (s := s) (r := { r with flags := f₁ }) (u := u) (operands := [v])
      (free := [.cf, .pf, .af, .sf, .of])
    exact ⟨f, .bind h₁ (.bind h₂ h₃)⟩
  | false =>
    have ⟨b, h₃⟩ := may_shows (s := s) (r := { r with flags := f₁ }) .scanKeepsFlags
    cases b with
    | true => exact ⟨f₁, .bind h₁ (.bind h₂ (.bind h₃ .ret))⟩
    | false =>
      have ⟨f, h₄⟩ := may_undefine (s := s) (r := { r with flags := Flags.only .zf (v.toNat == 0) f₁ })
        (u := u) (operands := [v]) (free := [.pf])
      exact ⟨f, .bind h₁ (.bind h₂ (.bind h₃ (.bind .ret h₄)))⟩

/-- **The models differ.** On a processor that may clear the upper half, `bsrl %ecx, %eax` with zero
in `ecx` and some bit set in the upper half of `rax` has an outcome that Kraken's model rules out.
`ScanWitness.lean` has such a processor and such a state. -/
theorem bsr_differs_on [Labels] (choice : (s.config.cfg.profile .zeroScanClearsUpperHalf).admits true)
    (h : At s late W p r x k r x) (zero : k.regs.get (.low .rcx .W32) = 0)
    (upper : 2 ^ 32 ≤ (k.regs.get64 .rax).toNat) :
    ¬ CoversOn (· = s.config) p (.bsr (.low .rax .W32) (.reg (.low .rcx .W32)))
      (.bitOps (.scan .high .b32 .rax (.reg (.low .rcx)))) := by
  intro cover
  let r₁ : Regs := { r with gpr := r.gpr.set .rax (Bits.zext 64 (Bits.zext 32 (r.gpr.get .rax))) }
  have ⟨f, path⟩ := may_scan (s := s) (r := r₁) (u := .bsr) (v := Bits.zext 32 (r.gpr.get .rcx))
  have none : (Bits.zext 32 (r.gpr.get .rcx)).toNat = 0 := by
    rw [show r.gpr.get .rcx = _ from h.rel.gpr .rcx, low_bits]
    exact congrArg BitVec.toNat zero
  have w := cover s late W (fun m => m.data.regs = k.regs) k r x rfl h nofun (fun t => by
    show (MachineData.regs (if k.regs.get (.low .rcx .W32) == 0 then k else _)) = k.regs
    rw [zero]; rfl)
  have path : May s (Instr.dispatch (.bitOps (.scan .high .b32 .rax (.reg (.low .rcx))))) r ()
      { r₁ with flags := f } := by
    refine .bind .ret (.bind .ret (.bind (a := ()) (.bind .ret ?_) path))
    show May s (if (Bits.zext 32 (r.gpr.get .rcx)).toNat == 0 then _ else _) _ _ _
    rw [none]
    exact .bind (.choice choice .ret) .ret
  have ⟨_, _, k', pc, same, rel, _⟩ := Reaches.wp path w
  have now : r₁.gpr.get .rax = k'.regs.get64 .rax := rel.gpr .rax
  rw [show k'.regs = k.regs from same, ← h.rel.gpr .rax, Table.get_set, if_pos (by rfl)] at now
  rw [← h.rel.gpr .rax] at upper
  have now := congrArg BitVec.toNat now
  have := Nat.mod_lt (r.gpr.get .rax).toNat (show 0 < 2 ^ 32 by decide)
  simp only [Bits.zext, BitVec.toNat_setWidth] at now
  change _ = (r.gpr.get .rax).toNat at now
  change _ ≤ (r.gpr.get .rax).toNat at upper
  omega

/-- So the lemma for all processors, `Covers`, is false. -/
theorem bsr_differs [Labels] (choice : (s.config.cfg.profile .zeroScanClearsUpperHalf).admits true)
    (h : At s late W p r x k r x) (zero : k.regs.get (.low .rcx .W32) = 0)
    (upper : 2 ^ 32 ≤ (k.regs.get64 .rax).toNat) :
    ¬ Covers p (.bsr (.low .rax .W32) (.reg (.low .rcx .W32)))
      (.bitOps (.scan .high .b32 .rax (.reg (.low .rcx)))) :=
  fun cover => bsr_differs_on choice h zero upper fun s late W post k r x _ => cover s late W post k r x

end Agree
