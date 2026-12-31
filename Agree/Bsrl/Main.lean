module

public import Agree.Bsrl.Guard

/-!
# At each `bsrl` of the binary the source is not zero

`Inv` holds along a run: control is where it may arrive from outside the guards, or inside one of the four guards.
`inv_step` keeps it, in terms of Doppio's own `step`. It asks two things: that the instruction has passed the sweep
(`leads`), and that a `ret` goes where control may arrive. `Agree/Along/Good.lean` has both along every run.
-/

open Kraken.X64 Doppio
open Doppio.Bytes hiding step
open ConLecheX86.Start (Proc)
open Agree (step_mono)

@[expose] public section
namespace Bsrl

/-- The next instruction is a `ret`. -/
def AtRet (f : File) (p : Proc) : Prop :=
  ∃ (z w : Width) (next : Int64), f.fetch p.m.pc = some (.instr (.regular z w .ret), next)

/-- **What holds along a run**: control is where it may arrive, or inside one of the four guards. -/
def Inv (p : Proc) : Prop := Arrive p.m.pc ∨ ∃ w ∈ windows, Inside w p

theorem eq_addr {pc : Int64} {a : Nat} (h : pc.toBitVec.toNat = a) : pc = addr a := by
  subst h
  exact Int64.toBitVec_inj.mp (by simp [addr])

/-- **One step keeps `Inv`**, if the instruction, `d` of `n` bytes before the address `a`, has passed the sweep, and
if each `ret` goes to an address where control may arrive. -/
theorem inv_step {p : Proc} {d : Decoded} {n : Nat} {a : Int64} (hp : Inv p) (hf : binary.fetch p.m.pc = some (d, a))
    (hn : a.toBitVec.toNat - n = p.m.pc.toBitVec.toNat) (ok : leads d n a.toBitVec.toNat = true)
    (h0 : step binary p fun _ => True) (hr : AtRet binary p → step binary p fun q => Arrive q.m.pc) :
    step binary p Inv := by
  have guard {w : Window} (hw : w ∈ windows) (h : p.m.pc = addr w.and ∨ Inside w p) : step binary p Inv :=
    step_mono (fun _ h => h.elim (fun h => .inr ⟨w, hw, h⟩) .inl) (guard_step hw h)
  rcases hp with hp | ⟨w, hw, hi⟩
  · rcases leads_out ok (hn ▸ hp) with ok | ⟨w, hw, e⟩
    · refine step_mono (fun _ => .inl) ?_
      by_cases ha : AtRet binary p
      · exact hr ha
      · exact step_arrive hf (fun z w e => ha ⟨z, w, a, by rw [hf, e]⟩) ok h0
    · exact guard hw (.inl (eq_addr (hn ▸ e)))
  · exact guard hw (.inr hi)

/-- **At each `bsrl` the source is not zero.** -/
theorem inv_site {p : Proc} {w : Window} (h : Inv p) (hw : w ∈ windows) (here : p.m.pc = addr w.bsr) : edx p ≠ 0 := by
  have closed : ∀ w ∈ windows, arriveN (addr w.bsr).toBitVec.toNat = false := by decide +kernel
  have other : ∀ w ∈ windows, ∀ w' ∈ windows, addr w.bsr ≠ addr w'.je1 := by decide +kernel
  rcases h with h | ⟨w', hw', ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact absurd ((closed w hw).symm.trans (here ▸ h)) Bool.noConfusion
  · exact absurd (here.symm.trans h) (other w hw w' hw')
  · exact h

end Bsrl
