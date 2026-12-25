module

public import Bsrl.Main

/-!
# `Next` leaves nothing out

`step f p post` says that `post` holds of every state in which a step from `p` may end. `Next` is the relation of these
states: what holds of all of them holds in the sense of `step` (`next_complete`). So `Run` has every run that `step`
allows, and `bsrl_source_ne_zero` speaks of all of them.
-/

open Kraken.X64 Doppio Doppio.Bytes
open ConLecheX86.Start (Proc OsCall Input kernel CStr HasAt)

@[expose] public section
namespace Bsrl

theorem all_forall {ι : Type} {P : ι → MachineState → Prop} (e : Effects) (h0 : e.All fun _ => True)
    (h : ∀ i, e.All (P i)) : e.All fun m => ∀ i, P i m := by
  induction e with
  | done m => exact h
  | undefined k ih => exact fun v => ih v (h0 v) (fun i => h i v)
  | require_read_access _ k ih => exact ih () h0 h
  | require_write_access _ k ih => exact ih () h0 h
  | require_exec_access _ k ih => exact ih () h0 h
  | _ => exact h0

theorem cstr_len {m : DataMem} {p : BitVec 64} {s t : List UInt8} (h : CStr m p s) (h' : CStr m p t) :
    t.length ≤ s.length := by
  apply Nat.le_of_not_lt
  intro hl
  have a := h.1 s.length (by simp)
  have b := h'.1 s.length (by simp; omega)
  rw [a, List.getElem_append_left hl] at b
  have b := Option.some.inj b
  rw [List.getElem_append_right (Nat.le_refl _)] at b
  simp only [Nat.sub_self, List.getElem_cons_zero] at b
  exact h'.2.1 (b ▸ List.getElem_mem hl)

theorem cstr_unique {m : DataMem} {p : BitVec 64} {s t : List UInt8} (h : CStr m p s) (h' : CStr m p t) : s = t := by
  refine List.ext_getElem (Nat.le_antisymm (cstr_len h' h) (cstr_len h h')) fun i h1 h2 => ?_
  have a := h.1 i (by simp; omega)
  have b := h'.1 i (by simp; omega)
  rw [a, List.getElem_append_left h1, List.getElem_append_left h2] at b
  exact Option.some.inj b

theorem kernel_forall {ι : Type} [Nonempty ι] {image : Nat → Prop} {c : OsCall} {t : MachineData}
    {input : Option Input} {k : ι → BitVec 64 → DataMem → Option Input → Prop}
    (h : ∀ i, kernel image c t input (k i)) : kernel image c t input fun r m x => ∀ i, k i r m x := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h0 := h i0
  cases c <;> simp only [kernel] at h h0 ⊢
  case openat =>
    obtain ⟨a, b, c, n, hn, -⟩ := h0
    refine ⟨a, b, c, n, hn, fun r hr i => ?_, fun r hr i => ?_⟩ <;>
      obtain ⟨-, -, -, n', hn', e1, e2⟩ := h i <;> obtain rfl := cstr_unique hn hn'
    · exact e1 r hr
    · exact e2 r hr
  case read =>
    obtain ⟨g, a, b, c, d, -⟩ := h0
    refine ⟨g, a, b, c, d, fun m hm => ⟨fun r hr i => ?_, fun r hr hh i => ?_⟩⟩ <;>
      obtain ⟨g', a', -, -, -, e⟩ := h i <;> obtain rfl := Option.some.inj (a.symm.trans a')
    · exact (e m hm).1 r hr
    · exact (e m hm).2 r hr hh
  case mmap =>
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun r hr i => (h i).2.2.2.2.1 r hr, fun r hr i => (h i).2.2.2.2.2 r hr⟩
  case madvise =>
    rcases h0 with ⟨a, -⟩ | ⟨a, -⟩
    · refine .inl ⟨a, fun r i => ?_⟩
      rcases h i with ⟨-, e⟩ | ⟨b, -⟩
      · exact e r
      · rw [a] at b; exact absurd b (by decide)
    · refine .inr ⟨a, fun r m hm i => ?_⟩
      rcases h i with ⟨b, -⟩ | ⟨-, e⟩
      · rw [a] at b; exact absurd b (by decide)
      · exact e r m hm
  case write => exact fun r i => h i r

theorem step_forall {ι : Type} [Nonempty ι] {f : File} {p : Proc} {P : ι → Proc → Prop}
    (h : ∀ i, step f p (P i)) : step f p fun q => ∀ i, P i q := by
  obtain ⟨i0⟩ := id ‹Nonempty ι›
  unfold step at h ⊢
  cases hf : f.fetch p.m.pc with
  | none => simp only [hf] at h; exact h i0
  | some r =>
    obtain ⟨d, a⟩ := r
    simp only [hf] at h
    cases d with
    | syscall =>
      obtain ⟨c, hc, -⟩ := h i0
      refine ⟨c, hc, ?_⟩
      have hk : ∀ i, kernel f.image c p.m.data p.input _ := fun i => by
        obtain ⟨c', hc', e⟩ := h i
        obtain rfl : c' = c := by
          rw [hc] at hc'
          cases c <;> cases c' <;> first | rfl | exact absurd hc' (by decide)
        exact e
      have := kernel_forall hk
      revert this
      cases c <;> simp only [kernel] <;> grind
    | jcc cc c => exact h
    | instr i =>
      refine all_forall _ ?_ h
      have t : ∀ (e : Effects) (Q : MachineState → Prop), e.All Q → e.All fun _ => True := by
        intro e Q
        induction e with
        | done m => exact fun _ => trivial
        | undefined k ih => exact fun h v => ih v (h v)
        | require_read_access _ k ih => exact ih ()
        | require_write_access _ k ih => exact ih ()
        | require_exec_access _ k ih => exact ih ()
        | _ => exact id
      exact t _ _ (h i0)

theorem all_mono {P Q : MachineState → Prop} (hpq : ∀ m, P m → Q m) (e : Effects) : e.All P → e.All Q := by
  induction e with
  | done m => exact hpq m
  | undefined k ih => exact fun h v => ih v (h v)
  | require_read_access _ k ih => exact ih ()
  | require_write_access _ k ih => exact ih ()
  | require_exec_access _ k ih => exact ih ()
  | _ => exact id

theorem kernel_mono {image : Nat → Prop} {c : OsCall} {t : MachineData} {input : Option Input}
    {k k' : BitVec 64 → DataMem → Option Input → Prop} (hk : ∀ r m i, k r m i → k' r m i)
    (h : kernel image c t input k) : kernel image c t input k' := by
  cases c <;> simp only [kernel] at h ⊢ <;> grind

theorem step_mono {f : File} {p : Proc} {P Q : Proc → Prop} (hpq : ∀ q, P q → Q q) (h : step f p P) : step f p Q := by
  unfold step at h ⊢
  cases hf : f.fetch p.m.pc with
  | none => rw [hf] at h; exact h
  | some r =>
    obtain ⟨d, a⟩ := r
    rw [hf] at h
    cases d with
    | syscall => exact h.elim fun c hc => ⟨c, hc.1, kernel_mono (fun _ _ _ hk x y z w => hpq _ (hk x y z w)) hc.2⟩
    | jcc cc c => exact hpq _ h
    | instr i => exact all_mono (fun _ => hpq _) _ h

/-- **What holds of every `Next` state of `p` holds of every end of a step from `p`**, in the sense of Doppio's `step`. -/
theorem next_complete {f : File} {p : Proc} {post : Proc → Prop} (h0 : step f p fun _ => True)
    (h : ∀ q, Next f p q → post q) : step f p post := by
  letI : Nonempty {P : Proc → Prop // step f p P} := ⟨⟨_, h0⟩⟩
  have key : step f p fun q => ∀ P : {P : Proc → Prop // step f p P}, P.1 q := step_forall fun P => P.2
  exact step_mono (fun q hq => h q ⟨h0, fun P hP => hq ⟨P, hP⟩⟩) key

end Bsrl

#print axioms Bsrl.next_complete
