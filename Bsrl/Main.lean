module

public import Bsrl.Sound
public import Bsrl.Guard

/-!
# At each `bsrl` of the binary the source is not zero

For Doppio's own `step`, on the bytes of the file its theorem names. The one hypothesis is about `ret`.
-/

open Kraken.X64 Doppio Doppio.Bytes
open ConLecheX86.Start (Proc)

@[expose] public section
namespace Bsrl

/-- A run of the file `f` from `p`, one step after the other. -/
inductive Run (f : File) (p : Proc) : Proc → Prop
  | start : Run f p p
  | step {q r : Proc} : Run f p q → Next f q r → Run f p r

/-- The next instruction is a `ret`. -/
def AtRet (f : File) (p : Proc) : Prop :=
  ∃ (z w : Width) (next : Int64), f.fetch p.m.pc = some (.instr (.regular z w .ret), next)

/-- `a` is the address after a `call` of the binary. -/
def AfterCall (a : Int64) : Prop :=
  ∃ (pc : Int64) (z w : Width) (t : RelRegOrMem),
    startN pc.toBitVec.toNat = true ∧ binary.fetch pc = some (.instr (.regular z w (.call t)), a)

/-- The addresses of the four `bsrl %edx, %ecx`. -/
def sites : List Int64 := [0x2001fa40, 0x2001faba, 0x2001fbc8, 0x2001fc3a]

/-- What holds along a run. -/
def Inv (p : Proc) : Prop := Arrive p.m.pc ∨ ∃ w ∈ windows, Inside w p

/-- **No instruction outside the guards leads into one behind its `andl`**, `ret` apart: an unconditional statement on
one step of the binary. -/
theorem step_outside {p q : Proc} (hp : startN p.m.pc.toBitVec.toNat = true) (hr : ¬ AtRet binary p)
    (h : Next binary p q) : Arrive q.m.pc := by
  obtain ⟨d, a, hf, hok⟩ := fetch_ok hp
  exact next_arrive hf (fun z w e => hr ⟨z, w, a, by rw [hf, e]⟩) hok h

theorem and_window {n : Nat} (h : startN n = false) (ha : arriveN n = true) : ∃ w ∈ windows, n = w.and := by
  simp only [arriveN, h, Bool.false_or, Bool.or_eq_true] at ha
  rcases ha with h | h | h | h <;> have h := Nat.eq_of_beq_eq_true h <;> subst h
  · exact ⟨_, .head _, rfl⟩
  · exact ⟨_, .tail _ (.head _), rfl⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), rfl⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩

theorem inv_step {p q : Proc} (hp : Inv p) (hr : AtRet binary p → Arrive q.m.pc) (h : Next binary p q) : Inv q := by
  rcases hp with hp | ⟨w, hw, hi⟩
  · cases hs : startN p.m.pc.toBitVec.toNat with
    | true =>
      by_cases ha : AtRet binary p
      · exact .inl (hr ha)
      · exact .inl (step_outside hs ha h)
    | false =>
      obtain ⟨w, hw, e⟩ := and_window hs hp
      have e : p.m.pc = addr w.and := by
        rw [← e]
        exact Int64.toBitVec_inj.mp (by simp [addr])
      exact (guard_step hw (.inl e) h).elim (fun h => .inr ⟨w, hw, h⟩) .inl
  · exact (guard_step hw (.inr hi) h).elim (fun h => .inr ⟨w, hw, h⟩) .inl

/-- **The address after every `call` of the binary is outside the guards.** -/
theorem arrive_afterCall {a : Int64} (h : AfterCall a) : Arrive a := by
  obtain ⟨pc, z, w, t, hs, hf⟩ := h
  obtain ⟨d, a', hf', hok⟩ := fetch_ok hs
  rw [hf] at hf'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf')
  rcases t with (_ | c | _ | _ | _) | _ | _ <;> try exact Bool.noConfusion hok
  simp only [okAt, Bool.and_eq_true] at hok
  exact hok.1

theorem inv_run {p0 : Proc} (h0 : Arrive p0.m.pc)
    (hret : ∀ q r, Run binary p0 q → AtRet binary q → Next binary q r → Arrive r.m.pc) :
    ∀ p, Run binary p0 p → Inv p := by
  intro p h
  induction h with
  | start => exact .inl h0
  | step hq hn ih => exact inv_step ih (fun ha => hret _ _ hq ha hn) hn

theorem site_not_arrive : ∀ x ∈ sites, arriveN x.toBitVec.toNat = false := by
  intro x hx
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

theorem site_not_je1 : ∀ w ∈ windows, addr w.je1 ∉ sites := by
  intro w hw
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide +kernel

theorem inv_site {p : Proc} (h : Inv p) (hs : p.m.pc ∈ sites) : edx p ≠ 0 := by
  rcases h with h | ⟨w, hw, ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact absurd (Eq.trans (Eq.symm h) (site_not_arrive _ hs)) Bool.noConfusion
  · exact absurd (h ▸ hs) (site_not_je1 w hw)
  · exact h

/-- The instruction at each of the four addresses is `bsrl %edx, %ecx`. -/
theorem sites_bsr : ∀ x ∈ sites, ∃ next, binary.fetch x =
    some (.instr (.regular .W64 .W32 (.bsr (.low .rcx .W32) (.reg (.low .rdx .W32)))), next) := by
  intro x hx
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨0x2001fa43, by decide +kernel⟩
  · exact ⟨0x2001fabd, by decide +kernel⟩
  · exact ⟨0x2001fbcb, by decide +kernel⟩
  · exact ⟨0x2001fc3d, by decide +kernel⟩

/-- **In every run of the binary from its entry in which each `ret` lands outside the guards, the source of the `bsrl` is
not zero whenever the process is at one of the four.** `args` is any command line: no premise of the safety theorem is
used other than the entry address. -/
theorem bsrl_source_ne_zero {args : List (List UInt8)} {p0 : Proc} (h0 : Entry binary args p0)
    (hret : ∀ q r, Run binary p0 q → AtRet binary q → Next binary q r → Arrive r.m.pc)
    {p : Proc} (h : Run binary p0 p) (hs : p.m.pc ∈ sites) :
    p.m.data.regs.get (.low .rdx .W32) ≠ (0 : BitVec 32) := by
  refine inv_site (inv_run ?_ hret p h) hs
  rw [h0.pc]
  show arriveN _ = true
  decide +kernel

/-- **The same when each `ret` goes to an address after some `call` of the binary.** -/
theorem bsrl_source_ne_zero_of_returns {args : List (List UInt8)} {p0 : Proc} (h0 : Entry binary args p0)
    (hret : ∀ q r, Run binary p0 q → AtRet binary q → Next binary q r → AfterCall r.m.pc)
    {p : Proc} (h : Run binary p0 p) (hs : p.m.pc ∈ sites) :
    p.m.data.regs.get (.low .rdx .W32) ≠ (0 : BitVec 32) :=
  bsrl_source_ne_zero h0 (fun q r hq ha hn => arrive_afterCall (hret q r hq ha hn)) h hs

/-- **From an `andl` of a guard, with no hypothesis**: a step stays `Inside` the guard, where the source at the `bsrl` is
not zero, or it leaves all four guards. -/
theorem inside_site {w : Window} {p : Proc} (hw : w ∈ windows) (h : Inside w p) (hs : p.m.pc ∈ sites) :
    p.m.data.regs.get (.low .rdx .W32) ≠ (0 : BitVec 32) := inv_site (.inr ⟨w, hw, h⟩) hs

end Bsrl

#print axioms Bsrl.bsrl_source_ne_zero
#print axioms Bsrl.bsrl_source_ne_zero_of_returns
#print axioms Bsrl.guard_step
#print axioms Bsrl.inside_site
#print axioms Bsrl.step_outside
#print axioms Bsrl.sites_bsr
