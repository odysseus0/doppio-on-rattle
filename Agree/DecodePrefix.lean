module

public import Doppio.Bytes.Decode

/-!
# Doppio's decoder does not look past the instruction

What `Doppio.Bytes.decode` reads from the front of some bytes does not change when more bytes follow.
-/

@[expose] public section
namespace Agree.Decode
open Doppio.Bytes Kraken.X64

/-- What `f` reads does not depend on the bytes that it leaves over. -/
def Local {α : Type} (f : List Nat → Option (α × List Nat)) : Prop :=
  ∀ bs a rest, f bs = some (a, rest) → ∀ more, f (bs ++ more) = some (a, rest ++ more)

theorem Local.none {α : Type} : Local fun _ => (Option.none : Option (α × List Nat)) :=
  fun _ _ _ h => nomatch h

theorem Local.some {α : Type} (a : α) : Local fun bs => some (a, bs) := by
  intro bs a' rest h more
  cases h; rfl

theorem Local.ok {w : Width} (op : Operation w) : Local (ok op) := Local.some _

theorem Local.bind {α β : Type} {f : List Nat → Option (α × List Nat)}
    {g : α × List Nat → Option (β × List Nat)} (hf : Local f) (hg : ∀ a, Local fun bs => g (a, bs)) :
    Local fun bs => (f bs).bind g := by
  intro bs b rest h more
  obtain ⟨⟨a, mid⟩, e, h⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨_, hf _ _ _ e more, hg _ _ _ _ h more⟩

theorem Local.map {α β : Type} {f : List Nat → Option (α × List Nat)}
    {g : α × List Nat → β × List Nat} (hf : Local f)
    (hg : ∀ a, Local fun bs => Option.some (g (a, bs))) : Local fun bs => (f bs).map g := by
  have := hf.bind (g := fun x => Option.some (g x)) hg
  simpa only [Option.map_eq_bind, Function.comp_def] using this

theorem Local.ite {α : Type} {c : Prop} {inst : List Nat → Decidable c}
    {f g : List Nat → Option (α × List Nat)} (hf : Local f) (hg : Local g) :
    Local fun bs => @_root_.ite _ c (inst bs) (f bs) (g bs) := by
  intro bs a rest h more
  dsimp only at h ⊢
  by_cases k : c
  · rw [ite_eq_left k] at h ⊢; exact hf _ _ _ h more
  · rw [ite_eq_right k] at h ⊢; exact hg _ _ _ h more

theorem Local.bindIte {α β : Type} {c : Prop} {inst : List Nat → Decidable c}
    {f : List Nat → Option (α × List Nat)} {g : α × List Nat → Option (β × List Nat)}
    (hf : Local f) (hg : ∀ a, Local fun bs => g (a, bs)) :
    Local fun bs => (f bs).bind fun x => @_root_.ite _ c (inst bs) (g x) Option.none := by
  intro bs a rest h more
  dsimp only at h ⊢
  by_cases k : c
  · simp only [ite_eq_left k] at h ⊢; exact hf.bind hg _ _ _ h more
  · simp only [ite_eq_right k] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h

theorem local_num : ∀ n, Local (num n)
  | 0 => Local.some _
  | n + 1 => by
    intro bs a rest h more
    cases bs with
    | nil => cases h
    | cons b bs => exact (local_num n).map (g := fun (v, r) => (b + 256 * v, r)) (fun _ => Local.some _) _ _ _ h more

theorem local_rel (n : Nat) : Local (rel n) := (local_num n).map fun _ => Local.some _
theorem local_imm (n : Nat) (w : Width) : Local (imm n w) := (local_num n).map fun _ => Local.some _

/-- `modrm` as a function whose result is a pair. -/
def modrm' (p : Prefixes) (bs : List Nat) : Option ((Nat × RM) × List Nat) :=
  (modrm p bs).map fun (r, m, rest) => ((r, m), rest)

theorem local_modrm' (p : Prefixes) : Local (modrm' p) := by
  have mem (r : Nat) (base idx) (n : Nat) : Local fun bs => ((rel n bs).map fun (d, rest) =>
      (r, RM.mem ⟨base, idx, .int64 d⟩, rest)).map fun (r, m, rest) => ((r, m), rest) := by
    simp only [Option.map_map]
    exact (local_rel n).map fun d => Local.some (r, RM.mem ⟨base, idx, .int64 d⟩)
  intro bs a rest h more
  unfold modrm' modrm at h ⊢
  cases bs with
  | nil => cases h
  | cons b bs =>
    dsimp only [List.cons_append] at h ⊢
    by_cases c : b / 64 = 3
    · rw [ite_eq_left c] at h ⊢
      cases h; rfl
    rw [ite_eq_right c] at h ⊢
    by_cases c : b % 8 = 4
    · rw [ite_eq_left c] at h ⊢
      cases bs with
      | nil => cases h
      | cons s bs =>
        dsimp only [List.cons_append] at h ⊢
        by_cases c : s % 8 = 5 ∧ b / 64 = 0
        · rw [ite_eq_left c] at h ⊢
          exact mem _ _ _ _ _ _ _ h more
        · rw [ite_eq_right c] at h ⊢
          exact mem _ _ _ _ _ _ _ h more
    rw [ite_eq_right c] at h ⊢
    by_cases c : b % 8 = 5 ∧ b / 64 = 0
    · rw [ite_eq_left c] at h ⊢
      exact mem _ _ _ _ _ _ _ h more
    · rw [ite_eq_right c] at h ⊢
      exact mem _ _ _ _ _ _ _ h more

theorem Local.modrm {β : Type} {p : Prefixes} {g : Nat × RM × List Nat → Option (β × List Nat)}
    (hr : ∀ r n, Local fun bs => g (r, .reg n, bs)) (hm : ∀ r a, Local fun bs => g (r, .mem a, bs)) :
    Local fun bs => (modrm p bs).bind g := by
  have := (local_modrm' p).bind (g := fun x => g (x.1.1, x.1.2, x.2)) fun a => match a with
    | (r, .reg n) => hr r n
    | (r, .mem a) => hm r a
  simpa only [modrm', Option.bind_map, Function.comp_def] using this

theorem Local.shift {w : Width} (k : Nat)
    (g : (RegOrMem w → ShiftCountExpr → Operation w) → Operation w) :
    Local fun bs => (Doppio.Bytes.shift k).bind fun f => Doppio.Bytes.ok (g f) bs := by
  cases Doppio.Bytes.shift (w := w) k with
  | none => exact Local.none
  | some f => exact Local.ok _

macro "local_step" : tactic => `(tactic| first
  | exact Local.none
  | exact Local.ok _
  | exact Local.some _
  | (refine Local.modrm (fun _ _ => ?_) (fun _ _ => ?_) <;> try dsimp only)
  | (refine Local.bindIte (local_imm _ _) fun _ => ?_; try dsimp only)
  | (refine Local.bind (local_imm _ _) fun _ => ?_; try dsimp only)
  | (refine Local.bind (local_rel _) fun _ => ?_; try dsimp only)
  | (refine Local.map (local_rel _) fun _ => ?_; try dsimp only)
  | exact Local.shift _ fun f => f _ _
  | refine Local.ite ?_ ?_
  | split)

theorem local_row (p : Prefixes) (op : Nat) : Local (row p op) := by
  unfold row
  dsimp only
  repeat' local_step

theorem local_row0F (p : Prefixes) (op : Nat) : Local (row0F p op) := by
  unfold row0F
  dsimp only
  repeat' local_step

/-- The operand-size prefix, and the bytes after it. -/
def sizePrefix : List Nat → Bool × List Nat
  | 0x66 :: rest => (true, rest)
  | bs => (false, bs)

/-- The REX prefix, and the bytes after it. -/
def rexPrefix (opsize : Bool) : List Nat → Prefixes × List Nat
  | b :: rest =>
    if 0x40 ≤ b ∧ b < 0x50 then
      (⟨opsize, true, b / 8 % 2 = 1, b / 4 % 2 * 8, b / 2 % 2 * 8, b % 2 * 8⟩, rest)
    else (⟨opsize, false, false, 0, 0, 0⟩, b :: rest)
  | [] => (⟨opsize, false, false, 0, 0, 0⟩, [])

/-- The second half of `prefixes`. -/
def rexPart (x : Bool × List Nat) : Prefixes × List Nat :=
  match x with
  | (opsize, bs) => match bs with
    | b :: rest =>
      if 0x40 ≤ b ∧ b < 0x50 then
        (⟨opsize, true, b / 8 % 2 = 1, b / 4 % 2 * 8, b / 2 % 2 * 8, b % 2 * 8⟩, rest)
      else (⟨opsize, false, false, 0, 0, 0⟩, bs)
    | [] => (⟨opsize, false, false, 0, 0, 0⟩, bs)

theorem prefixes_eq (bs : List Nat) :
    prefixes bs = rexPrefix (sizePrefix bs).1 (sizePrefix bs).2 := by
  obtain ⟨⟨o, l⟩, e⟩ : ∃ x, sizePrefix bs = x := ⟨_, rfl⟩
  rw [e]
  show rexPart (sizePrefix bs) = _
  rw [e]
  cases l <;> rfl

/-- The bytes after the prefixes. -/
theorem prefixes_append {bs : List Nat} {p : Prefixes} {b : Nat} {body : List Nat}
    (h : prefixes bs = (p, b :: body)) (more : List Nat) :
    prefixes (bs ++ more) = (p, b :: (body ++ more)) := by
  have rex {opsize : Bool} {bs : List Nat} (h : rexPrefix opsize bs = (p, b :: body)) :
      rexPrefix opsize (bs ++ more) = (p, b :: (body ++ more)) := by
    cases bs with
    | nil => simp [rexPrefix] at h
    | cons c bs =>
      unfold rexPrefix at h ⊢
      dsimp only [List.cons_append] at h ⊢
      by_cases k : 0x40 ≤ c ∧ c < 0x50
      · rw [ite_eq_left k] at h ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl
      · rw [ite_eq_right k] at h ⊢
        obtain ⟨rfl, e⟩ := Prod.mk.inj h
        cases e; rfl
  rw [prefixes_eq] at h ⊢
  have size : bs ≠ [] → sizePrefix (bs ++ more) = ((sizePrefix bs).1, (sizePrefix bs).2 ++ more) := by
    intro some
    cases bs with
    | nil => exact absurd rfl some
    | cons c bs =>
      by_cases k : c = 0x66
      · subst k; rfl
      · have e : ∀ l : List Nat, sizePrefix (c :: l) = (false, c :: l) := by
          intro l
          unfold sizePrefix
          split
          · rename_i e; cases e; exact absurd rfl k
          · rfl
        rw [List.cons_append, e, e]; rfl
  by_cases empty : bs = []
  · subst empty; simp [sizePrefix, rexPrefix] at h
  · rw [size empty]; exact rex h

/-- **The instruction at the front of some bytes stays the same when more bytes follow.** -/
theorem decode_append {bs : List Nat} {d : Decoded} {n : Nat} (h : decode bs = some (d, n))
    (more : List Nat) : decode (bs ++ more) = some (d, n) := by
  unfold decode at h ⊢
  obtain ⟨⟨p, body⟩, e⟩ : ∃ x, prefixes bs = x := ⟨_, rfl⟩
  rw [e] at h
  dsimp only at h
  cases body with
  | nil => cases h
  | cons op body =>
    rw [prefixes_append e]
    dsimp only at h ⊢
    obtain ⟨⟨d', rest⟩, out, h⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨(d', rest ++ more), ?_, ?_⟩
    · by_cases k : op = 0x0F
      · rw [ite_eq_left k] at out ⊢
        cases body with
        | nil => cases out
        | cons op body => exact local_row0F _ _ _ _ _ out more
      · rw [ite_eq_right k] at out ⊢
        exact local_row _ _ _ _ _ out more
    · dsimp only at h ⊢
      rw [show (bs ++ more).length - (rest ++ more).length = bs.length - rest.length by
        simp only [List.length_append]; omega]
      by_cases k : p.opsize = true ∧ ¬ d'.wide16 = true
      · rw [ite_eq_left k] at h; cases h
      · rw [ite_eq_right k] at h ⊢
        by_cases k : rest.length < bs.length
        · rw [ite_eq_left k] at h
          rw [ite_eq_left (by simp only [List.length_append]; omega)]
          exact h
        · rw [ite_eq_right k] at h; cases h

end Agree.Decode
