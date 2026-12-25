module

public import Agree.ConverseShifts

/-!
# Undefined flags after a product, a division and a scan

After `mul` and `imul` PF, AF, ZF and SF are undefined, after `div` all six flags, after `bsr` all but ZF.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags Operation)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x y : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop} {m : Kraken.MachineState MachineData} {n : Nat}

section
variable [Labels]

/-! ## Products -/

theorem product_sets {u : ChipResult} (frees : Frees s u) {a b : Bits n} {o : Bool} {old : Flags} :
    Sets s old (productFlags u a b o).write fun t => t.cf = o ∧ t.of = o := by
  refine (sets_leaving frees rfl).mono ?_
  rintro t ⟨cf, of⟩ g other
  cases g with
  | cf => exact cf
  | of => exact of
  | _ => exact absurd (by simp) other

/-- Values for the flags that a product leaves undefined, in Kraken's order. -/
structure FreeAfterProduct where
  (sf zf af pf : Bool)

/-- The flags after a product, `o` if it overflows. -/
def FreeAfterProduct.status (f : FreeAfterProduct) (o : Bool) : StatusFlags := ⟨o, f.pf, f.af, f.zf, f.sf, o⟩

/-- **`mul`**: PF, AF, ZF and SF may take any values. -/
theorem attains_mul {o : RegOrMem w} {i : Instr} (t : mulInstr p o = some i) (ok : Fine o) :
    Attains (Frees · .mul) (fun _ => True) p (.mul o) i := by
  unfold mulInstr at t
  split at t <;> cases t
  all_goals
    rename_i o
    refine .intro (fun _ => id) fun s W k r x frees _ strict h calm says m left => ?_
    let rest (b : (widthOf o).type) (k : MachineData) : Effects :=
      let a := k.regs.get (.low .rax (widthOf o))
      .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
        .done ⟨{ ((k.setReg (.low .rax (widthOf o)) (a * b)).setReg (.low .rdx (widthOf o))
          (.ofInt _ ((a.unsigned * b.unsigned) >>> (widthOf o).bits))) with
          status := ⟨(a * b).unsigned != a.unsigned * b.unsigned, pf, af, zf, sf,
            (a * b).unsigned != a.unsigned * b.unsigned⟩ }, p.upper⟩
    replace says : Allows W (fun _ => True) (o.interp k p rest) := says
    replace left : Leaves (o.interp k p rest) m := left
    have ⟨f, a⟩ : ∃ f : FreeAfterProduct, Allows W (· = m) (o.interp k p fun b k =>
        let a := k.regs.get (.low .rax (widthOf o))
        .done ⟨{ ((k.setReg (.low .rax (widthOf o)) (a * b)).setReg (.low .rdx (widthOf o))
          (.ofInt _ ((a.unsigned * b.unsigned) >>> (widthOf o).bits))) with
          status := f.status ((a * b).unsigned != a.unsigned * b.unsigned) }, p.upper⟩) := by
      refine pick_interp (T := fun (f : FreeAfterProduct) b k =>
        let a := k.regs.get (.low .rax (widthOf o))
        .done ⟨{ ((k.setReg (.low .rax (widthOf o)) (a * b)).setReg (.low .rdx (widthOf o))
          (.ofInt _ ((a.unsigned * b.unsigned) >>> (widthOf o).bits))) with
          status := f.status ((a * b).unsigned != a.unsigned * b.unsigned) }, p.upper⟩) says left
        fun b _ left => ?_
      obtain ⟨sf, zf, af, pf, left⟩ := left
      exact ⟨⟨sf, zf, af, pf⟩, left.symm⟩
    refine .step rfl (.via strict calm (h.readReg (.low .rax (widthOf o)) ?_))
    intro calm
    refine .via strict calm (h.read ok a fun b y h a => ?_)
    intro calm
    refine .via strict calm (h.writeReg (.low .rax (widthOf o)) _ fun r' h => ?_)
    intro calm
    refine .via strict calm (h.writeReg (.low .rdx (widthOf o)) _ fun r' h => ?_)
    intro calm
    refine h.reach calm (product_sets frees) (t := f.status ((k.regs.get (.low .rax (widthOf o)) * b).unsigned !=
      (k.regs.get (.low .rax (widthOf o))).unsigned * b.unsigned)) ?_ ?_
    · exact ⟨(unsigned_overflow _ b).symm, (unsigned_overflow _ b).symm⟩
    · generalize k.regs.get (.low .rax (widthOf o)) = u at a ⊢
      exact results (post := (· = m)) (product_low .unsigned u b) (product_high u b) a

theorem Held.lowProduct (h : Held s W p r₀ x₀ k r x) (calm : x.delayed = false) (frees : Frees s .imul)
    (some : 0 < n) {u v : Bits n} {t : StatusFlags} (cf : t.cf = ((u * v).signed != u.signed * v.signed))
    (of : t.of = ((u * v).signed != u.signed * v.signed)) :
    Can s (Insn.lowProduct .set u v) r x fun a r' y => u * v = a ∧ x = y ∧
      Held s W p r₀ x₀ { k with status := t } r' x := by
  refine .bind (product_sets (o := Sign.signed.overflows n (Sign.signed.product u v)) frees r x t rfl ?_ calm) ?_
  · rw [signed_overflow some]; exact ⟨cf, of⟩
  · rintro _ _ _ calm ⟨rfl, rfl⟩
    refine .done rfl calm ⟨(product_low ..).symm, rfl, h.setFlags ?_⟩
    rw [show r.flags = _ from h.rel.flags]
    rfl

/-- **`imul`**, with two or three operands: PF, AF, ZF and SF may take any values. -/
theorem attains_imul {d : Option (RegOrMem w)} {l : RegOrMem w} {o : Operand w} {i : Instr}
    (t : imulInstr p d l o = some i) (ok : Fine l) (ok' : FineSource o) :
    Attains (Frees · .imul) (fun _ => True) p (.imul d l o) i := by
  unfold imulInstr at t
  split at t <;> cases t
  · rename_i g o
    refine .intro (fun _ => id) fun s W k r x frees _ strict h calm says m left => ?_
    let u (k : MachineData) (v : BitVec 32) (t : Bool → StatusFlags) : Effects :=
      let a := k.regs.get (.low g .W32)
      .done ⟨{ k.setReg (.low g .W32) (a * v) with
        status := t ((a * v).signed != a.signed * v.signed) }, p.upper⟩
    let rest (v : BitVec 32) (k : MachineData) : Effects :=
      .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
        u k v fun c => ⟨c, pf, af, zf, sf, c⟩
    replace says : Allows W (fun _ => True) (o.interp k p rest) := by cases o <;> exact says
    replace left : Leaves (o.interp k p rest) m := by cases o <;> exact left
    have ⟨f, a⟩ : ∃ f : FreeAfterProduct, Allows W (· = m) (o.interp k p fun v k => u k v f.status) := by
      refine pick_interp (T := fun (f : FreeAfterProduct) v k => u k v f.status) says left fun v _ left => ?_
      obtain ⟨sf, zf, af, pf, left⟩ := left
      exact ⟨⟨sf, zf, af, pf⟩, left.symm⟩
    refine .step rfl (.via strict calm (h.readReg (.low g .W32) ?_))
    intro calm
    refine .via strict calm (h.read ok' a fun v y h a => ?_)
    intro calm
    refine .bind (h.lowProduct (n := 32) calm frees (by decide) (t := f.status _) rfl rfl) ?_
    rintro _ r' _ calm ⟨rfl, rfl, h⟩
    exact .of_runs strict calm (h.writeReg (.low g .W32) _ fun r' h => h.ends a)
  · rename_i g o
    refine .intro (fun _ => id) fun s W k r x frees _ strict h calm says m left => ?_
    let u (k : MachineData) (v : BitVec 64) (t : Bool → StatusFlags) : Effects :=
      let a := k.regs.get (.low g .W64)
      .done ⟨{ k.setReg (.low g .W64) (a * v) with
        status := t ((a * v).signed != a.signed * v.signed) }, p.upper⟩
    let rest (v : BitVec 64) (k : MachineData) : Effects :=
      .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
        u k v fun c => ⟨c, pf, af, zf, sf, c⟩
    replace says : Allows W (fun _ => True) (o.interp k p rest) := by cases o <;> exact says
    replace left : Leaves (o.interp k p rest) m := by cases o <;> exact left
    have ⟨f, a⟩ : ∃ f : FreeAfterProduct, Allows W (· = m) (o.interp k p fun v k => u k v f.status) := by
      refine pick_interp (T := fun (f : FreeAfterProduct) v k => u k v f.status) says left fun v _ left => ?_
      obtain ⟨sf, zf, af, pf, left⟩ := left
      exact ⟨⟨sf, zf, af, pf⟩, left.symm⟩
    refine .step rfl (.via strict calm (h.readReg (.low g .W64) ?_))
    intro calm
    refine .via strict calm (h.read ok' a fun v y h a => ?_)
    intro calm
    refine .bind (h.lowProduct (n := 64) calm frees (by decide) (t := f.status _) rfl rfl) ?_
    rintro _ r' _ calm ⟨rfl, rfl, h⟩
    exact .of_runs strict calm (h.writeReg (.low g .W64) _ fun r' h => h.ends a)
  · rename_i g o v
    refine .intro (fun _ => id) fun s W k r x frees _ strict h calm says m left => ?_
    let u (k : MachineData) (a : BitVec 32) (t : Bool → StatusFlags) : Effects := .done
      ⟨{ k.setReg (.low g .W32) (a * constant p .W32 v) with
        status := t ((a * constant p .W32 v).signed != a.signed * (constant p .W32 v).signed) }, p.upper⟩
    let rest (a : BitVec 32) (k : MachineData) : Effects :=
      .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
        u k a fun c => ⟨c, pf, af, zf, sf, c⟩
    replace says : Allows W (fun _ => True) (o.interp k p rest) := says
    replace left : Leaves (o.interp k p rest) m := left
    have ⟨f, a⟩ : ∃ f : FreeAfterProduct, Allows W (· = m) (o.interp k p fun a k => u k a f.status) := by
      refine pick_interp (T := fun (f : FreeAfterProduct) a k => u k a f.status) says left fun v _ left => ?_
      obtain ⟨sf, zf, af, pf, left⟩ := left
      exact ⟨⟨sf, zf, af, pf⟩, left.symm⟩
    refine .step rfl (.via strict calm (h.read ok a fun a y h e => ?_))
    intro calm
    refine .bind (h.lowProduct (n := 32) calm frees (by decide) (t := f.status _) rfl rfl) ?_
    rintro _ r' _ calm ⟨rfl, rfl, h⟩
    exact .of_runs strict calm (h.writeReg (.low g .W32) _ fun r' h => h.ends e)
  · rename_i g o v
    refine .intro (fun _ => id) fun s W k r x frees _ strict h calm says m left => ?_
    let u (k : MachineData) (a : BitVec 64) (t : Bool → StatusFlags) : Effects := .done
      ⟨{ k.setReg (.low g .W64) (a * constant p .W64 v) with
        status := t ((a * constant p .W64 v).signed != a.signed * (constant p .W64 v).signed) }, p.upper⟩
    let rest (a : BitVec 64) (k : MachineData) : Effects :=
      .undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
        u k a fun c => ⟨c, pf, af, zf, sf, c⟩
    replace says : Allows W (fun _ => True) (o.interp k p rest) := says
    replace left : Leaves (o.interp k p rest) m := left
    have ⟨f, a⟩ : ∃ f : FreeAfterProduct, Allows W (· = m) (o.interp k p fun a k => u k a f.status) := by
      refine pick_interp (T := fun (f : FreeAfterProduct) a k => u k a f.status) says left fun v _ left => ?_
      obtain ⟨sf, zf, af, pf, left⟩ := left
      exact ⟨⟨sf, zf, af, pf⟩, left.symm⟩
    refine .step rfl (.via strict calm (h.read ok a fun a y h e => ?_))
    intro calm
    refine .bind (h.lowProduct (n := 64) calm frees (by decide) (t := f.status _) rfl rfl) ?_
    rintro _ r' _ calm ⟨rfl, rfl, h⟩
    exact .of_runs strict calm (h.writeReg (.low g .W64) _ fun r' h => h.ends e)

/-! ## Division -/

theorem undefined_sets {u : ChipResult} (frees : Frees s u) {operands : List (Bits n)} {old : Flags} :
    Sets s old (undefinedFlags u operands).write fun _ => True :=
  (sets_leaving frees rfl).mono fun _ _ g other => absurd (by cases g <;> simp) other

/-- **`div`**, where there is a quotient: all six flags may take any values. -/
theorem attains_div {o : RegOrMem w} {i : Instr} (t : divInstr p o = some i) (ok : Fine o) :
    Attains (Frees · .div) (fun _ => True) p (.div o) i := by
  unfold divInstr at t
  split at t <;> cases t
  all_goals
    rename_i o
    refine .intro (fun _ => id) fun s W k r x frees _ strict h calm says m left => ?_
    let u (b : (widthOf o).type) (k : MachineData) (next : MachineData → Effects) : Effects :=
      let n := BitVec.toNat (k.regs.get (.low .rdx (widthOf o))) * 2 ^ (widthOf o).bits +
        BitVec.toNat (k.regs.get (.low .rax (widthOf o)))
      if b == 0 || (BitVec.ofNat (widthOf o).bits (n / b.toNat)).toNat != n / b.toNat then .divide_error
      else next ((k.setReg (.low .rax (widthOf o)) (.ofNat _ (n / b.toNat))).setReg
        (.low .rdx (widthOf o)) (.ofNat _ (n % b.toNat)))
    replace says : Allows W (fun _ => True) (o.interp k p fun b k => u b k fun k =>
      .undefined fun status : StatusFlags => .done ⟨{ k with status }, p.upper⟩) := says
    replace left : Leaves (o.interp k p fun b k => u b k fun k =>
      .undefined fun status : StatusFlags => .done ⟨{ k with status }, p.upper⟩) m := left
    have ⟨f, a⟩ : ∃ status : StatusFlags, Allows W (· = m) (o.interp k p fun b k => u b k fun k =>
        .done ⟨{ k with status }, p.upper⟩) := by
      refine pick_interp (T := fun (status : StatusFlags) b k => u b k fun k => .done ⟨{ k with status }, p.upper⟩)
        says left fun b a left => ?_
      dsimp only [u] at a left ⊢
      split at a
      · exact a.elim
      · rename_i no
        rw [if_neg no] at left
        obtain ⟨status, left⟩ := left
        refine ⟨status, ?_⟩
        rw [if_neg no]
        exact left.symm
    refine .step rfl (.via strict calm (h.readReg (.low .rdx (widthOf o)) ?_))
    intro calm
    refine .via strict calm (h.readReg (.low .rax (widthOf o)) ?_)
    intro calm
    refine .via strict calm (h.read ok a fun b y h a => ?_)
    intro calm
    obtain ⟨some, small, a⟩ := Allows.divides a
    obtain ⟨fine, eq, em⟩ := quotient some small
    refine .step (when_false fine) ?_
    refine .via strict calm (h.writeReg (.low .rax (widthOf o)) _ fun r' h => ?_)
    intro calm
    refine .via strict calm (h.writeReg (.low .rdx (widthOf o)) _ fun r' h => ?_)
    intro calm
    exact h.reach calm (undefined_sets frees) (t := f) trivial (results (post := (· = m)) eq em a)

/-! ## Scans -/

/-- An AMD processor that surely keeps the upper half of the destination, or may keep it. -/
structure ScansAsAmd (s : WpEnv) : Prop where
  amd : s.env.cpu.vendor = .amd
  keeps : (s.config.cfg.profile .zeroScanClearsUpperHalf).admits false
  frees : Frees s .bsr

theorem scan_sets (amd : s.env.cpu.vendor = .amd) {u : ChipResult} (frees : Frees s u) {v : Bits n} {old : Flags} :
    Sets s old (setScanFlags u v) fun t => t.zf = (v.toNat == 0) := by
  rintro r x t rfl zf calm
  refine .step rfl (.step (a := true) (r' := { r with flags := r.flags.set (v.toNat == 0) .zf }) ?_ ?_)
  · show Prog.ret (s.env.cpu.hasQuirk .scanFreesFlags, _) = _
    rw [CpuModel.hasQuirk, amd]
    rfl
  · refine can_undefine (r := { r with flags := r.flags.set (v.toNat == 0) .zf }) frees calm rfl fun g other => ?_
    cases g with
    | zf => exact zf
    | _ => exact absurd (by simp) other

theorem can_index {z : Size} {g : Gpr} {v : Bits z.bits} (zero : v.toNat = 0) (calm : x.delayed = false)
    (keeps : (s.config.cfg.profile .zeroScanClearsUpperHalf).admits false) :
    Can s (writeIndex .high z g v) r x fun _ r' y => r = r' ∧ x = y := by
  refine .step rfl ?_
  dsimp only
  rw [if_pos (beq_iff_eq.2 zero)]
  by_cases b32 : z = .b32
  · subst b32
    refine .bind (can_shows (Q := fun b r' y => false = b ∧ r = r' ∧ x = y) keeps calm ⟨rfl, rfl, rfl⟩) ?_
    rintro _ _ _ calm ⟨rfl, rfl, rfl⟩
    exact .done rfl calm ⟨rfl, rfl⟩
  · rw [show (z == .b32) = false from beq_false_of_ne b32]
    exact .done rfl calm ⟨rfl, rfl⟩

/-- **`bsr` on an AMD processor**: all flags but ZF may take any values, and a source of zero may leave the
destination alone. -/
theorem attains_bsr {g : Kraken.X64.Reg w} {o : RegOrMem w} {i : Instr} (t : bsrInstr p g o = some i)
    (ok : Fine o) : Attains ScansAsAmd (fun _ => True) p (.bsr g o) i := by
  unfold bsrInstr at t
  split at t <;> cases t
  all_goals
    rename_i g o
    refine .intro (fun _ h => ⟨h.amd, h.keeps, h.frees⟩) fun s W k r x here _ strict h calm says m left => ?_
    let u (v : (widthOf o).type) (k : MachineData) (status : StatusFlags) : Effects :=
      .done ⟨{ (if v == 0 then k else k.setReg (.low g (widthOf o))
        (BitVec.ofNat (widthOf o).bits ((widthOf o).bits - 1) - v.clz)) with
          status := { status with zf := v == 0 } }, p.upper⟩
    replace says : Allows W (fun _ => True) (o.interp k p fun v k => .undefined (u v k)) := says
    replace left : Leaves (o.interp k p fun v k => .undefined (u v k)) m := left
    have ⟨f, a⟩ : ∃ status, Allows W (· = m) (o.interp k p fun v k => u v k status) :=
      pick_interp (T := fun status v k => u v k status) says left fun v _ ⟨status, left⟩ => ⟨status, left.symm⟩
    refine .step rfl (.via strict calm (h.read ok a fun v y h a => ?_))
    intro calm
    dsimp only [u] at a
    by_cases zero : v = 0
    · rw [if_pos (beq_iff_eq.2 zero)] at a
      refine .bind (can_index (congrArg BitVec.toNat zero) calm here.keeps) ?_
      rintro _ _ _ calm ⟨rfl, rfl⟩
      exact h.reach calm (scan_sets here.amd here.frees) (t := { f with zf := v == 0 }) (by subst zero; rfl) a
    · have pos : BitVec.toNat v ≠ 0 := fun e => zero (BitVec.eq_of_toNat_eq e)
      rw [if_neg (by simpa using zero), ← log2_clz zero (by decide)] at a
      refine .via strict calm (runs_index (fun e => absurd e pos) fun _ =>
        h.writeReg (.low g (widthOf o)) (BitVec.ofNat (widthOf o).bits (Nat.log2 (BitVec.toNat v))) fun r' h => ?_)
      intro calm
      exact h.reach calm (scan_sets here.amd here.frees) (t := { f with zf := v == 0 })
        ((beq_false_of_ne zero).trans (beq_false_of_ne pos).symm) a

end
end Agree
