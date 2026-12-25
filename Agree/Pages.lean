module

public import X86Demo.Proofs.Instructions

/-!
# Paging answers, in any order

An access of a few bytes may cross a page or a cache line. Rattle's model then translates the parts on
their own: one after another, twice, or interleaved. `Finds` describes such a tree of requests. Every
way through it ends in a fault on a mapped page, after which the instruction starts again, or in a
result with the property `P`.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem

variable {α β γ : Type}

/-- `t` asks only for translations and choices. `late` says that one translation has faulted. -/
inductive Finds (s : WpEnv) (saved : Regs) : Bool → (α → Prop) → Prog α → Prop
  | ret {late P a} : P a → Finds s saved late P (.ret a)
  | fault {P la acc cause} : (s.space.lookup acc.kind la.toNat).isSome →
      Finds s saved true P (.exit (.raise (.pageFault la acc cause)))
  | choice {late P d k} : (∀ b, Finds s saved late P (k b)) → Finds s saved late P (.ask (.choice d) k)
  | any {late P n k} : (∀ v, v ≤ n → Finds s saved late P (k v)) →
      Finds s saved late P (.ask (.any n) k)
  | translate {late P la acc k} : Req.Modelled s.space saved (.translate la acc) →
      (s.space.lookup acc.kind la.toNat).isSome →
      Finds s saved late P (k (s.space.translate la acc)) →
      (∀ cause, Finds s saved true P (k (.pageFault cause))) →
      Finds s saved late P (.ask (.translate la acc) k)

namespace Finds
variable {s : WpEnv} {saved : Regs} {late late' : Bool} {P Q : α → Prop} {R : β → Prop}
  {S : γ → Prop} {B : Bool → Prop}

theorem mono {t : Prog α} (f : Finds s saved late P t) (h : ∀ a, P a → Q a)
    (l : late = true → late' = true) : Finds s saved late' Q t := by
  induction f generalizing late' with
  | ret p => exact .ret (h _ p)
  | fault found => exact l rfl ▸ .fault found
  | choice _ ih => exact .choice fun b => ih b h l
  | any _ ih => exact .any fun v le => ih v le h l
  | translate m some _ _ ih ih' => exact .translate m some (ih h l) fun c => ih' c h fun _ => rfl

theorem bind {t : Prog α} {g : α → Prog β} (f : Finds s saved late P t)
    (h : ∀ late' a, (late = true → late' = true) → P a → Finds s saved late' R (g a)) :
    Finds s saved late R (t.bind g) := by
  induction f with
  | ret p => exact h _ _ id p
  | fault found => exact .fault found
  | choice _ ih => exact .choice fun b => ih b h
  | any _ ih => exact .any fun v le => ih v le h
  | translate m some _ _ ih ih' =>
    exact .translate m some (ih h) fun c => ih' c fun l a _ p => h l a (fun _ => by simp_all) p

/-- As `bind`, when the rest does not depend on an earlier fault. -/
theorem bind' {t : Prog α} {g : α → Prog β} (f : Finds s saved late P t)
    (h : ∀ a, P a → Finds s saved false R (g a)) : Finds s saved late R (t.bind g) :=
  f.bind fun _ a _ p => (h a p).mono (fun _ => id) nofun

theorem shows {d : Choice} (h : ∀ b, B b) : Finds s saved late B (Prog.shows d) :=
  .choice fun b => .ret (h b)

theorem anyUpTo {n : Nat} {N : Nat → Prop} (h : ∀ v, v ≤ n → N v) :
    Finds s saved late N (Prog.anyUpTo n) := by
  unfold Prog.anyUpTo
  split
  · exact .ret (h 0 (Nat.zero_le _))
  · exact .any fun v le => .ret (h v le)

theorem anyBool (h : ∀ b, B b) : Finds s saved late B Prog.anyBool :=
  .bind (.any (P := fun _ => True) fun _ _ => .ret trivial) fun _ v _ _ => .ret (h (v != 0))

/-! ## Several trees -/

theorem overtake {resume : Prog β → Prog γ} {u : Prog β} (g : Finds s saved late R u)
    (h : ∀ late' v, (late = true → late' = true) → Finds s saved late' R v →
      Finds s saved late' S (resume v)) :
    Finds s saved late S (Prog.overtake resume u) := by
  have any {l} : Finds s saved l (fun _ => True) Prog.anyBool :=
    .anyBool fun _ => trivial
  induction g with
  | ret p => exact h _ _ id (.ret p)
  | fault found =>
    rw [Prog.overtake]
    refine .bind any fun l b le _ => ?_
    obtain rfl := le rfl
    cases b
    · exact h _ _ id (.fault found)
    · exact .fault found
  | choice k ih =>
    rw [Prog.overtake]
    refine .bind any fun l b le _ => ?_
    cases b
    · exact h _ _ le (.choice fun b => (k b).mono (fun _ => id) le)
    · exact .choice fun b => (ih b h).mono (fun _ => id) le
  | any k ih =>
    rw [Prog.overtake]
    refine .bind any fun l b le _ => ?_
    cases b
    · exact h _ _ le (.any fun v m => (k v m).mono (fun _ => id) le)
    · exact .any fun v m => (ih v m h).mono (fun _ => id) le
  | translate m some k k' ih ih' =>
    rw [Prog.overtake]
    refine .bind any fun l b le _ => ?_
    cases b
    · exact h _ _ le (.translate m some (k.mono (fun _ => id) le) k')
    · exact .translate m some ((ih h).mono (fun _ => id) le)
        fun c => ih' c fun l v e => h l v fun _ => e rfl

theorem interleave {t : Prog α} {u : Prog β} (f : Finds s saved late P t)
    (le : late = true → late' = true) (g : Finds s saved late' R u) :
    Finds s saved late' (fun x => P x.1 ∧ R x.2) (Prog.interleave t u) := by
  induction f generalizing u late' with
  | ret p => exact g.bind fun _ _ _ r => .ret ⟨p, r⟩
  | fault found => exact g.overtake fun l _ le' _ => le' (le rfl) ▸ .fault found
  | choice _ ih => exact g.overtake fun l _ le' r => .choice fun b => ih b (le' ∘ le) r
  | any _ ih => exact g.overtake fun l _ le' r => .any fun v m => ih v m (le' ∘ le) r
  | translate m some _ _ ih ih' =>
    exact g.overtake fun l _ le' r => .translate m some (ih (le' ∘ le) r) fun c =>
      ih' c (fun _ => rfl) (r.mono (fun _ => id) fun _ => rfl)

/-- Two trees under any order. -/
theorem parAll {d : Choice} {t u : Prog α} (f : Finds s saved false P t)
    (g : Finds s saved false Q u) :
    Finds s saved late (fun xs => ∃ a b, xs = [a, b] ∧ P a ∧ Q b) (Prog.parAll d [t, u]) := by
  refine .bind' (P := fun _ => True) (.shows fun _ => trivial) fun b _ => ?_
  cases b
  · exact .bind' f fun a p => .bind' (.bind' g fun b q => .bind' (P := fun x => x = []) (.ret rfl)
      fun _ e => .ret (P := fun x => ∃ b, x = [b] ∧ Q b) ⟨b, by rw [e], q⟩) fun _ ⟨b, e, q⟩ =>
      .ret ⟨a, b, by rw [e], p, q⟩
  · refine .bind' (.interleave f id (.bind' (.interleave g id (.ret (P := (· = [])) rfl))
      fun x y => .ret (P := fun x => ∃ b, x = [b] ∧ Q b) ⟨x.1, by rw [y.2], y.1⟩)) fun x y => ?_
    obtain ⟨p, b, e, q⟩ := y
    exact .ret ⟨x.1, b, by rw [e], p, q⟩

theorem wp {x : InstrState} {t : Prog α} (f : Finds s x.saved x.delayed P t)
    (restarts : s.Restarts x) : s.Wp t x fun a y => P a ∧ y.saved = x.saved ∧ y.mem = x.mem := by
  obtain ⟨saved, mem, delayed⟩ := x
  change Finds s saved delayed P t at f
  induction f with
  | ret p => exact ⟨p, rfl, rfl⟩
  | fault found => exact restarts _ _ _ found
  | choice _ ih => exact ⟨trivial, fun b _ => ih b restarts⟩
  | any _ ih => exact ⟨trivial, fun v le => ih v le restarts⟩
  | translate m some _ _ ih ih' =>
    exact ⟨m, ih restarts, fun c => ih' c restarts, fun a beyond => by simp [beyond.refused] at some⟩

/-- As `wp`, when the faults of the tree are caught. -/
theorem wp_attempt {x : InstrState} {t : Prog α} (f : Finds s x.saved x.delayed P t) :
    s.Wp (Prog.attempt t) x fun a y => y.saved = x.saved ∧ y.mem = x.mem ∧
      match a with
      | .inr v => P v
      | .inl e => y.delayed = true ∧ ∃ la acc cause, e = .pageFault la acc cause ∧
          (s.space.lookup acc.kind la.toNat).isSome := by
  obtain ⟨saved, mem, delayed⟩ := x
  change Finds s saved delayed P t at f
  induction f with
  | ret p => exact ⟨rfl, rfl, p⟩
  | fault found => exact ⟨rfl, rfl, rfl, _, _, _, rfl, found⟩
  | choice _ ih => exact ⟨trivial, fun b _ => ih b⟩
  | any _ ih => exact ⟨trivial, fun v le => ih v le⟩
  | translate m some _ _ ih ih' =>
    exact ⟨m, ih, fun c => ih' c, fun a beyond => by simp [beyond.refused] at some⟩

end Finds

/-! ## Locating an access -/

variable {s : WpEnv} {saved : Regs} {kind : AccessKind} {la : U64} {size : Nat} {loc : Loc}

/-- The bytes from `la` on are at these physical addresses. -/
def Located (space : AddressSpace) (kind : AccessKind) (la size : Nat) (loc : Loc) : Prop :=
  loc.map some = (List.range' la size).map (space.lookup kind)

theorem Located.length {space : AddressSpace} {la : Nat} (l : Located space kind la size loc) :
    loc.length = size := by
  simpa using congrArg List.length l

theorem Located.append {space : AddressSpace} {la m n : Nat} {l l' : Loc}
    (h : Located space kind la m l) (h' : Located space kind (la + m) n l') :
    Located space kind la (m + n) (l ++ l') := by
  rw [Located, List.map_append, h, h', ← List.map_append, List.range'_append_1]

/-- The process may use the bytes from `la` on, which are in the lower half. -/
structure Usable (space : AddressSpace) (kind : AccessKind) (la size : Nat) : Prop where
  low : la + size ≤ 2 ^ 47
  found : ∀ i, i < size → (space.lookup kind (la + i)).isSome

theorem lookup_page {space : AddressSpace} {la a : Nat} (found : space.lookup kind la = some a)
    {i : Nat} (one : la % pageBytes + i < pageBytes) : space.lookup kind (la + i) = some (a + i) := by
  unfold pageBytes at one
  have page : (la + i) / pageBytes = la / pageBytes := by unfold pageBytes; omega
  rw [AddressSpace.lookup, Option.map_eq_some_iff] at found
  obtain ⟨m, mapped, rfl⟩ := found
  rw [AddressSpace.lookup, page, mapped, Option.map_some]
  exact congrArg some (by unfold pageBytes PAddr; omega)

theorem finds_translate {late : Bool} {a : PAddr} (plain : Plain saved.user)
    (shadow : kind = .read ∨ kind = .write) (low : la.toNat < 2 ^ 47)
    (found : s.space.lookup kind la.toNat = some a) :
    Finds s saved late (· = a) (Physical.translate la ⟨kind, .user, .b64⟩) := by
  have modelled : Req.Modelled s.space saved (.translate la ⟨kind, .user, .b64⟩) := by
    rcases shadow with rfl | rfl <;>
      simp [Req.Modelled, Access.isShadow, plain.keys, canonical_low low, Access.isUser]
  rw [Physical.translate, wrap64]
  refine .translate modelled (by rw [found]; rfl) ?_ fun cause => .fault (by rw [found]; rfl)
  rw [AddressSpace.translate, found]
  exact .ret rfl

theorem finds_page {late : Bool} (plain : Plain saved.user) (shadow : kind = .read ∨ kind = .write)
    (use : Usable s.space kind la.toNat size) (pos : 0 < size)
    (one : la.toNat % pageBytes + size ≤ pageBytes) :
    Finds s saved late (Located s.space kind la.toNat size)
      (Physical.locateInPage la size ⟨kind, .user, .b64⟩) := by
  have ⟨a, found⟩ := Option.isSome_iff_exists.1 (use.found 0 pos)
  rw [Nat.add_zero] at found
  refine .bind' (finds_translate plain shadow (by have := use.low; omega) found) ?_
  rintro _ rfl
  refine .ret (List.ext_getElem (by simp) fun i h _ => ?_)
  have within : i < size := by simpa using h
  simp [lookup_page found (i := i) (by omega)]

theorem Usable.head {space : AddressSpace} {la m n : Nat} (use : Usable space kind la (m + n)) :
    Usable space kind la m :=
  ⟨by have := use.low; omega, fun i h => use.found i (by omega)⟩

theorem Usable.tail {space : AddressSpace} {la m n : Nat} (use : Usable space kind la (m + n)) :
    Usable space kind (la + m) n :=
  ⟨by have := use.low; omega, fun i h => Nat.add_assoc .. ▸ use.found (m + i) (by omega)⟩

theorem finds_lines {late : Bool} (plain : Plain saved.user) (shadow : kind = .read ∨ kind = .write)
    (use : Usable s.space kind la.toNat size) (pos : 0 < size)
    (one : la.toNat % pageBytes + size ≤ pageBytes) :
    Finds s saved late (Located s.space kind la.toNat size)
      (Physical.locateLines la size ⟨kind, .user, .b64⟩) := by
  have whole {late} := finds_page (late := late) plain shadow use pos one
  rw [Physical.locateLines]
  dsimp only
  split
  · exact whole
  · rename_i cross
    generalize first : lineBytes - la.toNat % lineBytes = m at cross ⊢
    have small : 0 < m ∧ m < size := by
      have : ¬ size ≤ m := fun h => cross (leb_iff.2 h)
      unfold lineBytes at first
      omega
    obtain ⟨n, rfl⟩ : ∃ n, size = m + n := ⟨size - m, by omega⟩
    have next : (la + Bits.ofNat 64 m).toNat = la.toNat + m :=
      toNat_add (by have := use.low; omega)
    refine .bind' (P := fun _ => True) (.shows fun _ => trivial) fun b _ => ?_
    cases b
    · exact whole
    · refine .bind' (finds_page plain shadow use.head small.1 (by omega)) fun l h => ?_
      refine .bind' (finds_page (size := m + n - m) plain shadow ?_ (by omega) ?_) fun l' h' =>
        .ret ?_
      · rw [next, Nat.add_sub_cancel_left]
        exact use.tail
      · rw [next]
        have : (la.toNat + m) % pageBytes = la.toNat % pageBytes + m := by
          unfold pageBytes at one ⊢
          omega
        omega
      · rw [next, Nat.add_sub_cancel_left] at h'
        exact h.append h'

/-- An access of at most a page, wherever it starts. -/
theorem finds_locate {late : Bool} (plain : Plain saved.user) (shadow : kind = .read ∨ kind = .write)
    (use : Usable s.space kind la.toNat size) (pos : 0 < size) (small : size ≤ 64) :
    Finds s saved late (Located s.space kind la.toNat size)
      (Physical.locate la size ⟨kind, .user, .b64⟩) := by
  rw [Physical.locate]
  dsimp only
  generalize first : min size (pageBytes - la.toNat % pageBytes) = m
  split
  · rename_i same
    obtain rfl : m = size := by simpa using same
    exact finds_lines plain shadow use pos (by omega)
  · rename_i cross
    have cross : m ≠ size := by simpa using cross
    have inside : 0 < m ∧ m < size ∧ m = pageBytes - la.toNat % pageBytes := by
      unfold pageBytes at first ⊢
      omega
    obtain ⟨n, rfl⟩ : ∃ n, size = m + n := ⟨size - m, by omega⟩
    have next : (la + Bits.ofNat 64 m).toNat = la.toNat + m :=
      toNat_add (by have := use.low; omega)
    have pages : List.range ((m + n - m - 1) / pageBytes + 1) = [0] := by
      rw [show (m + n - m - 1) / pageBytes = 0 by unfold pageBytes; omega]
      rfl
    have rest : min pageBytes (m + n - m) = n := by unfold pageBytes; omega
    rw [pages]
    simp only [List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero, rest]
    have both {late d} := Finds.parAll (late := late) (d := d)
      (finds_page plain shadow use.head inside.1 (by unfold pageBytes at inside ⊢; omega))
      (finds_page (size := n) (la := la + Bits.ofNat 64 m) plain shadow (next ▸ use.tail) (by omega)
        (by
          rw [next]
          have : (la.toNat + m) % pageBytes = 0 := by unfold pageBytes at inside ⊢; omega
          unfold pageBytes at this ⊢
          omega))
    refine .bind' (P := fun ls => ∃ a b, ls = [a, b] ∧ Located s.space kind la.toNat m a ∧
      Located s.space kind (la + Bits.ofNat 64 m).toNat n b) ?_ ?_
    · refine .bind' both fun ls h => .bind' (P := fun _ => True) (.shows fun _ => trivial)
        fun b _ => ?_
      cases b
      · exact .ret h
      · exact both
    · rintro _ ⟨a, b, rfl, h, h'⟩
      rw [next] at h'
      exact .ret (by simpa using h.append h')

/-- Locating an operand in ordinary user code asks only for paging. -/
theorem locate_eq {r : Regs} {env : Env} {seg : Seg} (o : Ordinary s.config r)
    (unbased : Segmentation.longModeBase r seg = 0#64) (use : Usable s.space kind la.toNat size)
    (pos : 0 < size) : Sem.locate seg la size kind env r =
      (Physical.locate la size ⟨kind, .user, .b64⟩).bind fun a => .ret (a, r) := by
  refine bind_done (o.linearAligned (.flat unbased ⟨use.low, pos⟩) ⟨use.low, pos⟩) ?_
  exact bind_done (o.programAccess _) rfl

/-- Locate an operand in ordinary user code. -/
theorem runs_locate {r : Regs} {x : InstrState} {seg : Seg} {Q : Loc → Regs → InstrState → Prop}
    (o : Ordinary s.config r) (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (unbased : Segmentation.longModeBase r seg = 0#64) (shadow : kind = .read ∨ kind = .write)
    (use : Usable s.space kind la.toNat size) (pos : 0 < size) (small : size ≤ 64)
    (k : ∀ loc y, Located s.space kind la.toNat size loc → y.saved = x.saved → y.mem = x.mem →
      Q loc r y) : s.Runs (Sem.locate seg la size kind) r x Q := by
  refine .bind (.done (o.linearAligned (.flat unbased ⟨use.low, pos⟩) ⟨use.low, pos⟩) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  exact .lift (.mono ((finds_locate plain shadow use pos small).wp restarts) fun loc y h =>
    k loc y h.1 h.2.1 h.2.2)

end Agree
