module

public import Agree.Along.Family

/-!
# Doppio's theorem at the copies

Doppio proves that a run ends safely in every layout of the program that has the checker's text and the tables in
place. The file's own layout is one (`home`), and each copy with an address moved away is another (`home_twin`). So a
run goes through all of them side by side, and no return goes to an address that is not directly after a call
(`runs`).
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open Doppio Doppio.Bytes
open Agree.Decode (Boundary)
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start

variable {f : File} {code ro : Program}

namespace Laid
variable {Λ : Layer f code ro} {rest : Program} [W : WellFormedLayout (Start.code ++ rest)] (P : Laid Λ rest)
include P

set_option quotPrecheck false in
/-- Where the directive `k` begins, counted from the start of the program. -/
local notation "offset" => (Start.code ++ rest).toExecutable.sizeBefore

/-! ## Doppio's theorem at the copies -/

omit P in
/-- A part of tables is in the copy where it was. -/
theorem twin_part (t : {S // Fine Λ rest S}) {p : Part} {K : Nat} (P : Laid Λ rest)
    (hK : PartAt Λ.labels (Start.code ++ rest) W.toLayout p K) (fits : p.s.addr + p.o' < 2 ^ 64)
    (data : ∀ d ∈ p.ds, isInstrDir d = false) (tables : ∀ o, p.o ≤ o → o ≤ p.o' → DataAt Λ (p.s.addr + o)) :
    PartAt Λ.labels (Start.code ++ newRest t.1 Start.code rest) t.2.movable.layout.toLayout p K := by
  have no : ∀ n, DataAt Λ (Λ.start.addr + n) → t.1 n = false := fun n h =>
    Bool.eq_false_iff.mpr fun s => t.2.tables n s h
  have fixed : ∀ i o, i ≤ p.ds.length → @walk Λ.labels p.s p.o (p.ds.take i) = some o →
      t.1 (offset (K + i)) = false := by
    intro i o hi w
    refine no _ ?_
    rw [P.place hK fits hi w]
    obtain ⟨o₂, h4, h5⟩ := @walk_take Λ.labels p.s _ _ _ hK.seg.holds i
    obtain rfl : o₂ = o := Option.some.inj (h4.symm.trans w)
    exact tables _ (@walk_le Λ.labels p.s _ _ _ w) (@walk_le Λ.labels p.s _ _ _ h5)
  refine ⟨⟨fun i hi => ?_, fun i inst h => ?_, hK.seg.holds⟩, ?_⟩
  · rw [t.2.movable.get, hK.seg.sits i hi, List.getElem?_eq_getElem hi]
    have hd := List.getElem?_eq_getElem hi
    obtain ⟨o, o', w1, w2, w3⟩ := @walk_at Λ.labels p.s _ _ _ hK.seg.holds _ _ hd
    have a := fixed i o (Nat.le_of_lt hi) w1
    have b : t.1 (offset (K + i + 1)) = false := fixed (i + 1) o' hi w3
    have hd' := (hK.seg.sits i hi).trans hd
    have step := before_succ hd'
    generalize p.ds[i] = d at hd' ⊢
    cases d with
    | byteArray arr =>
      rw [size_array hd'] at step
      have : newSize t.1 Start.code rest (K + i) = arr.size := by
        unfold newSize
        rw [up_of a, up_of b]
        omega
      simp [fill, this]
    | _ => rfl
  · exact nomatch data _ (List.mem_of_getElem? h)
  · rw [t.2.movable.addr_all, ← hK.addr]
    show moved t.1 W.start (W.start + Int64.ofNat _) = _
    have lt : offset K < 2 ^ 64 := by
      rw [before_min]; exact before_lt (rest := rest) _ (Nat.min_le_right _ _)
    refine (moved_at _ _ lt).trans ?_
    have s : t.1 (offset K) = false := fixed 0 p.o (Nat.zero_le _) rfl
    rw [up_of s]
    rfl

/-- The layout of the bytes is a home of Doppio's theorem. -/
theorem home : Home Λ rest where
  shape := P.shape
  startRo := P.parts _ (by simp [Layer.rest])
  textRo := P.parts _ (by simp [Layer.rest])
  text := by
    obtain ⟨K, hK⟩ := P.parts Λ.pText (by simp [Layer.rest])
    refine ⟨K, hK.isInfix, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ : V2.InBlock ((Start.code ++ rest).toExecutable.addrOf K).toBitVec
      (offset (K + code.length) - offset K) x := hx
    have size : offset (K + code.length) - offset K = Λ.text.filesz - 0 := hK.size
    have a : Λ.start.addr + offset K = Λ.text.addr + 0 :=
      P.place hK (part_fits (Λ := Λ) (p := Λ.pText) (by simp [Layer.rest])) (Nat.zero_le _) rfl
    have order := Λ.order
    rw [P.addr_nat, a, Nat.mod_eq_of_lt (by omega)]
    exact image_of Λ (g := Λ.text) (by simp) (by omega) (by omega)

/-- Each copy is one, too. -/
theorem home_twin {F : Kraken.Label → Bool} (R : Regular Λ F) (t : {S // Fine Λ rest S}) :
    @Home f code ro Λ (newRest t.1 Start.code rest) t.2.movable.layout := by
  letI := t.2.movable.layout
  refine @Home.mk f code ro Λ _ t.2.movable.layout ((P.family R).shape t) ?_ ?_ ?_
  · obtain ⟨K, hK⟩ := P.parts Λ.pStartRo (by simp [Layer.rest])
    refine ⟨K, twin_part t P hK (part_fits (Λ := Λ) (by simp [Layer.rest])) (no_instr start_ro_data)
      fun o h1 h2 => .inl ?_⟩
    have : Λ.pStartRo.o' = Λ.startRo.filesz := rfl
    exact ⟨by show _ ≤ Λ.startRo.addr + o; omega, by show Λ.startRo.addr + o ≤ _; omega⟩
  · obtain ⟨K, hK⟩ := P.parts Λ.pTextRo (by simp [Layer.rest])
    refine ⟨K, twin_part t P hK (part_fits (Λ := Λ) (by simp [Layer.rest])) (fun d hd => ?_)
      fun o h1 h2 => .inr (.inr ?_)⟩
    · have := List.all_eq_true.mp Λ.ro_dirs d hd
      cases d <;> first | rfl | exact nomatch this
    have : Λ.pTextRo.o' = Λ.textRo.filesz := rfl
    exact ⟨by show _ ≤ Λ.textRo.addr + o; omega, by show Λ.textRo.addr + o ≤ _; omega⟩
  · obtain ⟨K, hK⟩ := P.parts Λ.pText (by simp [Layer.rest])
    refine ⟨K, List.isInfixAt_iff_getElem?.mpr fun i hi => ?_, fun x hx => ?_⟩
    · have hd := List.getElem?_eq_getElem hi
      have c := List.all_eq_true.mp Λ.code_dirs _ (List.getElem_mem hi)
      rw [t.2.movable.get, (hK.seg.sits i hi).trans hd]
      generalize code[i] = d at c ⊢
      cases d <;> first | rfl | exact nomatch c
    · have hx : V2.InBlock ((Start.code ++ newRest t.1 Start.code rest).toExecutable.addrOf K).toBitVec
        ((Start.code ++ newRest t.1 Start.code rest).toExecutable.sizeBefore (K + code.length) -
          (Start.code ++ newRest t.1 Start.code rest).toExecutable.sizeBefore K) x := hx
      obtain ⟨i, hi, rfl⟩ := hx
      have lo := t.2.movable.before_all K
      have hi' := t.2.movable.before_all (K + code.length)
      have fits := part_fits (Λ := Λ) (p := Λ.pText) (by simp [Layer.rest])
      have a : Λ.start.addr + offset K = Λ.text.addr + 0 :=
        P.place hK fits (Nat.zero_le _) rfl
      have size : offset (K + code.length) - offset K = Λ.text.filesz - 0 := hK.size
      have mono := (Start.code ++ rest).toExecutable.sizeBefore_mono (show K ≤ K + code.length by omega)
      have ends : t.1 (offset (K + code.length)) = false :=
        Bool.eq_false_iff.mpr fun s => t.2.tables _ s (.inr (.inl (by omega)))
      rw [up_of ends] at hi'
      have order := Λ.order
      have lt : offset K < 2 ^ 64 := by omega
      have le := Bool.toNat_le (t.1 (offset K))
      have at_ : ((Start.code ++ newRest t.1 Start.code rest).toExecutable.addrOf K).toBitVec.toNat =
          Λ.start.addr + up t.1 (offset K) := by
        rw [t.2.movable.addr_all]
        refine (congrArg (fun x : Int64 => x.toBitVec.toNat) (moved_at t.1 W.start lt)).trans ?_
        rw [P.base, ← Int64.ofNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        unfold up
        omega
      rw [at_]
      unfold up at lo ⊢
      rw [Nat.mod_eq_of_lt (by omega)]
      exact image_of Λ (g := Λ.text) (by simp) (by omega) (by omega)

/-- **Along every run of the file's program, each return is to an address after a call.** -/
theorem runs {F : Kraken.Label → Bool} (R : Regular Λ F) {good : ByteArray → Prop}
    (h64 : System.Platform.numBits = 64) (h : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro)
    {args : List (List UInt8)} {p : Proc} (hp : Entry f args p) :
    Eventually (StepAlong (host rest) f.image (Own p) (ArgByte args p) (Readable f args p) (Writable p))
      (@Ended (host rest) ⟨fun name => fileArg (args.drop 1) = some name, good⟩) p := by
  have pc : p.m.pc = (Start.code ++ rest).toExecutable.addrOf 0 := by
    rw [hp.pc, Λ.entry_eq, Kraken.Executable.addrOf_zero]
    exact P.base.symm
  refine (P.family R).runs (p := p) ?_ fun t => ?_
  · have live := P.home.live h64 h hp
    rw [← pc] at live
    exact live
  · letI := t.2.movable.layout
    have live := (P.home_twin R t).live h64 h hp
    rw [t.2.movable.addr_all, ← pc] at live
    exact live

end Laid

end Agree.Along
