module

public import Agree.Model.Pages

/-!
# The pieces of a load or store

A load or store that is not promised to be atomic is cut into pieces, which are issued in any order.
Whatever the cut and the order, the pieces of a load make up the value in memory, and the pieces of a
store leave it there.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Physical

variable {α : Type} {s : WpEnv} {saved : Regs} {late : Bool}

theorem finds_reorder {passes : α → α → Bool} {xs : List α} :
    Finds s saved late (·.Perm xs) (Prog.reorder passes xs) := by
  induction xs generalizing late with
  | nil => exact .ret .rfl
  | cons a xs ih =>
    refine .bind' ih fun ys p => .bind' (.anyUpTo (N := fun _ => True) fun _ _ => trivial)
      fun i _ => .ret ?_
    refine List.perm_middle.trans (.cons a ?_)
    rw [List.take_append_drop]
    exact p

theorem finds_arrange {atomicity isStore} {xs : List α} :
    Finds s saved late (·.Perm xs) (arrange atomicity isStore xs) := by
  unfold arrange Prog.shuffle Prog.reorders
  split
  · refine .bind' (P := fun _ => True) ?_ fun b _ => ?_
    · split
      · exact .ret trivial
      · exact .shows fun _ => trivial
    · split
      · exact finds_reorder
      · exact .ret .rfl
  · exact finds_reorder

/-- The pieces, in some order, are exactly the bytes of `loc`, each with its place in it. -/
structure Cut (loc : Loc) (ps : List Piece) : Prop where
  inside : ∀ p ∈ ps, ∀ i, i < p.loc.length → p.loc[i]? = loc[p.offset + i]?
  covers : ∀ k, k < loc.length → ∃ p ∈ ps, p.offset ≤ k ∧ k < p.offset + p.loc.length

theorem Cut.perm {loc : Loc} {ps qs : List Piece} (c : Cut loc ps) (h : qs.Perm ps) : Cut loc qs :=
  ⟨fun p m => c.inside p (h.mem_iff.1 m), fun k l =>
    have ⟨p, m, r⟩ := c.covers k l
    ⟨p, h.mem_iff.2 m, r⟩⟩

theorem Cut.whole {loc : Loc} : Cut loc [⟨0, loc⟩] :=
  ⟨by simp, fun k l => ⟨_, .head _, by simp, by simpa using l⟩⟩

/-- Consecutive groups, numbered from `k`, that make up `xs`. -/
inductive Consecutive : Nat → List (Nat × List α) → List α → Prop
  | nil {k} : Consecutive k [] []
  | cons {k ys gs xs} : ys ≠ [] → Consecutive (k + ys.length) gs xs →
      Consecutive k ((k, ys) :: gs) (ys ++ xs)

theorem consecutive_groups {starts : Nat → Bool} {xs : List α} {k : Nat} :
    Consecutive k (groups starts k xs) xs := by
  induction xs generalizing k with
  | nil => exact .nil
  | cons x xs ih =>
    have next := ih (k := k + 1)
    rw [groups]
    generalize groups starts (k + 1) xs = gs at next
    cases next with
    | nil => exact .cons (ys := [x]) nofun .nil
    | @cons _ ys gs xs some rest =>
      rw [join]
      split
      · exact .cons (ys := [x]) nofun (.cons some rest)
      · exact .cons (ys := x :: ys) nofun (by
          rwa [List.length_cons, Nat.add_comm ys.length, ← Nat.add_assoc])

theorem Consecutive.inside {gs : List (Nat × List α)} {xs : List α} {k : Nat}
    (c : Consecutive k gs xs) : ∀ g ∈ gs, k ≤ g.1 ∧
      ∀ i, i < g.2.length → g.2[i]? = xs[g.1 - k + i]? := by
  induction c with
  | nil => nofun
  | @cons k ys gs xs _ _ ih =>
    refine List.forall_mem_cons.2 ⟨⟨Nat.le_refl _, fun i h => ?_⟩, fun g m => ?_⟩
    · simp [List.getElem?_append_left h]
    · have ⟨le, same⟩ := ih g m
      refine ⟨by omega, fun i h => ?_⟩
      rw [same i h, List.getElem?_append_right (by omega)]
      congr 1
      omega

theorem Consecutive.covers {gs : List (Nat × List α)} {xs : List α} {k : Nat}
    (c : Consecutive k gs xs) : ∀ i, i < xs.length →
      ∃ g ∈ gs, g.1 ≤ k + i ∧ k + i < g.1 + g.2.length := by
  induction c with
  | nil => nofun
  | @cons k ys gs xs _ _ ih =>
    intro i h
    by_cases here : i < ys.length
    · exact ⟨_, .head _, by dsimp only; omega, by dsimp only; omega⟩
    · rw [List.length_append] at h
      have ⟨g, m, l, u⟩ := ih (i - ys.length) (by omega)
      exact ⟨g, .tail _ m, by omega, by omega⟩

theorem cut_cut {starts : Nat → Bool} {loc : Loc} : Cut loc (cut starts ⟨0, loc⟩) := by
  have c : Consecutive 0 (groups (fun k => starts (k - Piece.offset ⟨0, loc⟩)) 0 loc) loc :=
    consecutive_groups
  constructor
  · intro p m i h
    obtain ⟨g, held, rfl⟩ := List.mem_map.1 m
    simpa using (c.inside g held).2 i h
  · intro k l
    have ⟨g, m, r⟩ := c.covers k l
    exact ⟨_, List.mem_map.2 ⟨g, m, rfl⟩, by simpa using r⟩

theorem finds_split {cpu : CpuModel} {isStore : Bool} {loc : Loc} :
    Finds s saved late (Cut loc) (split cpu .ordinary isStore ⟨0, loc⟩) := by
  have any {d late} : Finds s saved late (fun _ => True) (Prog.shows d) := .shows fun _ => trivial
  refine .bind' (P := fun _ => True) ?_ fun b _ => ?_
  · unfold tears
    split
    · exact .ret trivial
    · exact any
  · cases b
    · exact .ret .whole
    · refine .bind' (P := fun _ => True) ?_ fun starts _ =>
        finds_arrange.mono (fun ps h => cut_cut.perm h) id
      refine .bind' (P := fun _ => True) any fun b _ => ?_
      cases b
      · refine .bind' (P := fun _ => True) ?_ fun _ _ => .ret trivial
        cases isStore
        · exact .ret trivial
        · exact any
      · refine .bind' (P := fun _ => True) ?_ fun _ _ => .ret trivial
        exact .bind' any fun _ _ => .ret trivial

/-! ## Loads -/

theorem getLsbD_lane {n : Nat} (v : Bits n) (k i : Nat) (h : i < 8) :
    (v.lane 8 k).getLsbD i = v.getLsbD (8 * k + i) := by
  simp [Bits.lane, Bits.slice, Bits.zext, h]

theorem read_lane {t : Contents} {loc : Loc} {k a : Nat} (h : loc[k]? = some a) :
    (t.read (8 * loc.length) loc).lane 8 k = t.get a := by
  have held := (Contents.holds_place (t := t) (loc := loc) rfl).2 rfl
  exact (Contents.holds_iff.1 held (a, _)
    (List.mem_map.2 ⟨(a, k), List.mk_mem_zipIdx_iff_getElem?.2 h, rfl⟩)).symm

/-- The piece holds byte `k` of the operand. -/
def Holds (k : Nat) (p : Piece) : Prop := p.offset ≤ k ∧ k < p.offset + p.loc.length

instance {k p} : Decidable (Holds k p) := inferInstanceAs (Decidable (_ ∧ _))

variable {x : InstrState} {loc : Loc}

/-- One piece has the right bits in its place, and zeros elsewhere. -/
theorem piece_bit {seen : Contents} {n : Nat} {p : Piece} (size : n = 8 * loc.length)
    (inside : ∀ i, i < p.loc.length → p.loc[i]? = loc[p.offset + i]?)
    (same : ∀ a ∈ loc, seen.get a = x.mem.get a) {i : Nat} (h : i < n) :
    (Bits.zext n (seen.read (8 * p.loc.length) p.loc) <<< (8 * p.offset)).getLsbD i =
      ((x.mem.read n loc).getLsbD i && decide (Holds (i / 8) p)) := by
  subst size
  by_cases held : Holds (i / 8) p
  · obtain ⟨from', to⟩ := held
    have e := inside (i / 8 - p.offset) (by omega)
    rw [Nat.add_sub_cancel' from'] at e
    have here : i / 8 < loc.length := by omega
    have byte := read_lane (t := seen) (e.trans (List.getElem?_eq_getElem here))
    have byte' := read_lane (t := x.mem) (List.getElem?_eq_getElem here)
    rw [same _ (List.getElem_mem here), ← byte'] at byte
    have bit := congrArg (·.getLsbD (i % 8)) byte
    simp only [getLsbD_lane _ _ _ (Nat.mod_lt i (by omega : 0 < 8))] at bit
    rw [Nat.div_add_mod] at bit
    rw [← bit]
    simp only [Holds, from', to, BitVec.getLsbD_shiftLeft, h, Bits.zext, BitVec.getLsbD_setWidth]
    rw [show 8 * (i / 8 - p.offset) + i % 8 = i - 8 * p.offset by omega]
    simp [show ¬ i < 8 * p.offset by omega, show i - 8 * p.offset < 8 * loc.length by omega]
  · simp only [held, decide_false, Bool.and_false, BitVec.getLsbD_shiftLeft, h, Bits.zext,
      BitVec.getLsbD_setWidth]
    unfold Holds at held
    by_cases low : i < 8 * p.offset
    · simp [low]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp

theorem wp_loadPieces {n : Nat} {ps : List Piece} (size : n = 8 * loc.length)
    (permits : s.space.Permits .read loc) (stable : ∀ a ∈ loc, s.footprint.stable a)
    (inside : ∀ p ∈ ps, (∀ a ∈ p.loc, a ∈ loc) ∧
      ∀ i, i < p.loc.length → p.loc[i]? = loc[p.offset + i]?) :
    s.Wp (Prog.mapM (loadPiece n) ps) x fun vs y => y = x ∧
      ∀ i, i < n → vs.any (·.getLsbD i) =
        ((x.mem.read n loc).getLsbD i && ps.any fun p => decide (Holds (i / 8) p)) := by
  induction ps with
  | nil => exact ⟨rfl, by simp⟩
  | cons p ps ih =>
    have ⟨here, rest⟩ := List.forall_mem_cons.1 inside
    refine ⟨trivial, .inl ⟨fun a m => permits a (here.1 a m), fun seen same => ?_⟩⟩
    change s.Wp (Prog.bind (Prog.mapM (loadPiece n) ps) fun vs => .ret (_ :: vs)) x _
    refine WpEnv.Wp.bind (.mono (ih rest) ?_)
    rintro vs _ ⟨rfl, bits⟩
    refine ⟨rfl, fun i h => ?_⟩
    rw [List.any_cons, List.any_cons, bits i h,
      piece_bit size here.2 (fun a m => same a (stable a m)) h, Bool.and_or_distrib_left]

theorem foldl_or {n : Nat} (vs : List (Bits n)) (v : Bits n) (i : Nat) :
    (vs.foldl (· ||| ·) v).getLsbD i = (v.getLsbD i || vs.any (·.getLsbD i)) := by
  induction vs generalizing v with
  | nil => simp
  | cons w vs ih => simp [ih, Bool.or_assoc]

/-- **A load returns the value in memory**, however it is cut. -/
theorem wp_load {cpu : CpuModel} {n : Nat} {Q : Bits n → InstrState → Prop}
    (size : n = 8 * loc.length) (permits : s.space.Permits .read loc)
    (stable : ∀ a ∈ loc, s.footprint.stable a) (restarts : s.Restarts x)
    (k : ∀ y, y.saved = x.saved → y.mem = x.mem → Q (x.mem.read n loc) y) :
    s.Wp (Physical.load cpu .ordinary n loc) x Q := by
  refine WpEnv.Wp.bind (.mono (finds_split.wp restarts) ?_)
  rintro ps y ⟨cut, saved, mem⟩
  refine WpEnv.Wp.bind (.mono (wp_loadPieces size permits stable fun p m =>
    ⟨fun a inside => ?_, cut.inside p m⟩) ?_)
  · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    have e := cut.inside p m i h
    rw [List.getElem?_eq_getElem h] at e
    exact List.mem_of_getElem? e.symm
  · rintro vs _ ⟨rfl, bits⟩
    have whole : vs.foldl (· ||| ·) 0#n = x.mem.read n loc := by
      refine BitVec.eq_of_getLsbD_eq fun i h => ?_
      have ⟨p, m, held⟩ := cut.covers (i / 8) (by omega)
      rw [foldl_or, bits i h, mem, List.any_eq_true.2 ⟨p, m, decide_eq_true held⟩]
      simp
    show Q (vs.foldl (· ||| ·) 0#n) _
    rw [whole]
    exact k _ saved mem

/-! ## Stores -/

/-- `m'` is `m` with the bytes of `v` in those places of `loc` for which `now` holds. -/
structure Stored {n : Nat} (loc : Loc) (v : Bits n) (now : Nat → Prop) (m m' : Contents) : Prop where
  outside : ∀ a, a ∉ loc → m'.get a = m.get a
  there : ∀ k a, loc[k]? = some a → now k → m'.get a = v.lane 8 k
  notYet : ∀ k a, loc[k]? = some a → ¬ now k → m'.get a = m.get a

theorem lane_shift {n : Nat} (v : Bits n) (o j : Nat) :
    Bits.lane (v >>> (8 * o)) 8 j = v.lane 8 (o + j) := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  rw [getLsbD_lane _ _ _ h, getLsbD_lane _ _ _ h, BitVec.getLsbD_ushiftRight]
  congr 1
  omega

theorem stored_piece {n : Nat} {v : Bits n} {p : Piece} {m : Contents} (nodup : loc.Nodup)
    (within : p.loc ≠ [] → p.offset + p.loc.length ≤ loc.length)
    (inside : ∀ i, i < p.loc.length → p.loc[i]? = loc[p.offset + i]?) :
    Stored loc v (Holds · p) m (m.write (p.loc.place (v >>> (8 * p.offset)))) := by
  have mine {a j} (h : p.loc[j]? = some a) : loc[p.offset + j]? = some a := by
    have ⟨l, _⟩ := List.getElem?_eq_some_iff.1 h
    rw [← inside j l, h]
  have distinct : p.loc.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj lt same
    have same : p.loc[i]? = p.loc[j]? := by simp [hi, hj, same]
    have := within (by rintro e; simp [e] at hj)
    rw [inside i hi, inside j hj] at same
    have := (nodup.getElem?_inj (by omega)).1 same
    omega
  have outside {a} (h : a ∉ p.loc) :
      (m.write (p.loc.place (v >>> (8 * p.offset)))).get a = m.get a := by
    rw [Contents.get_write, written_outside (by rwa [Loc.place_loc])]
  refine ⟨fun a h => outside fun inside' => ?_, fun k a h held => ?_, fun k a h held => ?_⟩
  · have ⟨j, e⟩ := List.mem_iff_getElem?.1 inside'
    exact h (List.mem_of_getElem? (mine e))
  · obtain ⟨from', to⟩ := held
    have e := inside (k - p.offset) (by omega)
    rw [Nat.add_sub_cancel' from', h] at e
    have held := Contents.holds_iff.1 (m.holds_write (bytes := p.loc.place (v >>> (8 * p.offset)))
      (by rwa [Loc.place_loc])) (a, _)
      (List.mem_map.2 ⟨(a, k - p.offset), List.mk_mem_zipIdx_iff_getElem?.2 e, rfl⟩)
    rw [held, lane_shift, Nat.add_sub_cancel' from']
  · refine outside fun inside' => held ?_
    have ⟨j, e⟩ := List.mem_iff_getElem?.1 inside'
    have ⟨l, _⟩ := List.getElem?_eq_some_iff.1 e
    have ⟨l', _⟩ := List.getElem?_eq_some_iff.1 h
    have same : p.offset + j = k := by
      have := (nodup.getElem?_inj l').1 (h.trans (mine e).symm)
      omega
    exact ⟨by omega, by omega⟩

theorem Stored.trans {n : Nat} {v : Bits n} {now now' : Nat → Prop} {m m' m'' : Contents}
    (h : Stored loc v now m m') (h' : Stored loc v now' m' m'') :
    Stored loc v (fun k => now k ∨ now' k) m m'' where
  outside a out := (h'.outside a out).trans (h.outside a out)
  there k a at' some := by
    by_cases again : now' k
    · exact h'.there k a at' again
    · exact (h'.notYet k a at' again).trans (h.there k a at' (some.resolve_right again))
  notYet k a at' none := (h'.notYet k a at' (none ∘ .inr)).trans (h.notYet k a at' (none ∘ .inl))

theorem wp_storePieces {n : Nat} {v : Bits n} {kind : StoreKind} {ps : List Piece}
    (nodup : loc.Nodup) (permits : s.space.Permits .write loc)
    (writes : s.footprint.Writes loc)
    (inside : ∀ p ∈ ps, (∀ a ∈ p.loc, a ∈ loc) ∧
      (p.loc ≠ [] → p.offset + p.loc.length ≤ loc.length) ∧
      ∀ i, i < p.loc.length → p.loc[i]? = loc[p.offset + i]?) :
    s.Wp (Prog.forM (storePiece kind v) ps) x fun _ y => y.saved = x.saved ∧
      Stored loc v (fun k => ∃ p ∈ ps, Holds k p) x.mem y.mem := by
  induction ps generalizing x with
  | nil => exact ⟨rfl, fun _ _ => rfl, by simp, fun _ _ _ _ => rfl⟩
  | cons p ps ih =>
    have ⟨here, rest⟩ := List.forall_mem_cons.1 inside
    refine ⟨?_, ?_, WpEnv.Wp.mono (ih rest) fun _ y h => ⟨h.1, ?_⟩⟩
    · exact fun a m => permits a (here.1 a (by rwa [Loc.place_loc] at m))
    · exact fun a m => writes a (here.1 a (by rwa [Loc.place_loc] at m))
    · have all := (stored_piece (v := v) (m := x.mem) nodup here.2.1 here.2.2).trans h.2
      simpa using all

/-- **A store leaves its value in memory** and changes nothing else, however it is cut. -/
theorem wp_store {cpu : CpuModel} {n : Nat} {v : Bits n} {Q : Unit → InstrState → Prop}
    (small : n ≤ 64) (nodup : loc.Nodup) (permits : s.space.Permits .write loc)
    (writes : s.footprint.Writes loc) (restarts : s.Restarts x)
    (k : ∀ y, y.saved = x.saved → Stored loc v (fun _ => True) x.mem y.mem → Q () y) :
    s.Wp (Physical.store cpu .ordinary .plain loc v) x Q := by
  refine WpEnv.Wp.bind (.mono (finds_split.wp restarts) ?_)
  rintro ps y ⟨cut, saved, mem⟩
  have once : mayRepeat n ps = .ret ps := by
    have : (64 <ᵇ n) = false := Bool.eq_false_iff.2 fun h => by have := ltb_iff.1 h; omega
    rw [mayRepeat, this]
    rfl
  rw [storePieces, once]
  refine .mono (wp_storePieces nodup permits writes fun p m => ?_) fun _ z h =>
    k z (h.1.trans saved) ?_
  · have into i (h : i < p.loc.length) : p.offset + i < loc.length ∧ loc[p.offset + i]? = p.loc[i]? := by
      have e := cut.inside p m i h
      rw [List.getElem?_eq_getElem h] at e
      exact ⟨(List.getElem?_eq_some_iff.1 e.symm).1, cut.inside p m i h ▸ rfl⟩
    refine ⟨fun a inside => ?_, fun some => ?_, cut.inside p m⟩
    · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
      exact List.mem_of_getElem? ((into i h).2.trans (List.getElem?_eq_getElem h))
    · have := List.length_pos_iff.2 some
      have := (into (p.loc.length - 1) (by omega)).1
      omega
  · have stored := mem ▸ h.2
    exact ⟨stored.outside, fun i a e _ => stored.there i a e
      (cut.covers i (List.getElem?_eq_some_iff.1 e).1), fun _ _ _ no => (no trivial).elim⟩

end Agree
