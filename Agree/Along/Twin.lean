module

public import Agree.Along.Home
public import Agree.Along.Layout
public import Agree.Sweep.Walk
import all Doppio.Start.Text

/-!
# The layout of the bytes

`Laid` says that a layout of the start code and a rest is the one of the bytes of a file, and `Regular` what is asked
of the text and of the bytes besides Doppio's own `Layer`. For an instruction of the program, `Laid.instr` finds the
section that holds it and what the decoder reads there.
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open Doppio Doppio.Bytes
open Agree.Decode (Boundary)
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start

variable {f : File} {code ro : Program}

def okDir (F : Kraken.Label → Bool) : Directive → Bool
  | .instr i => okInstr F i
  | _ => true

/-- An address in one of the two tables, or directly after one or after the checker's code. -/
def DataAt (Λ : Layer f code ro) (a : Nat) : Prop :=
  (Λ.startRo.addr ≤ a ∧ a ≤ Λ.startRo.addr + Λ.startRo.filesz) ∨ a = Λ.text.addr + Λ.text.filesz ∨
    (Λ.textRo.addr ≤ a ∧ a ≤ Λ.textRo.addr + Λ.textRo.filesz)

/-- **What is asked of the text and of the bytes.** `F` says which labels an address may name. -/
structure Regular (Λ : Layer f code ro) (F : Kraken.Label → Bool) : Prop where
  /-- No constant of an instruction depends on its place. -/
  startForms : ∀ d ∈ Start.code, okDir F d = true
  textForms : ∀ d ∈ code, okDir F d = true
  /-- The labels that an address names are labels of the tables. -/
  data : ∀ l a, F l = true → Λ.labels.label? l = some a → DataAt Λ a.toBitVec.toNat
  /-- No `call` is one byte long. -/
  calls : ∀ s ∈ [Λ.start.section f, Λ.text.section f], ∀ (o n : Nat) (z w : Width) (t : RelRegOrMem),
    Boundary s o → o < s.size → decode (s.bytes o 15) = some (.instr (.regular z w (.call t)), n) → 2 ≤ n
  /-- Neither code section ends with an instruction of one byte. -/
  startEnd : ∀ d, decode ((Λ.start.section f).bytes (Λ.os - 1) 15) ≠ some (d, 1)
  textEnd : ∀ d, decode ((Λ.text.section f).bytes (Λ.text.filesz - 1) 15) ≠ some (d, 1)

/-! ## What `resolve` keeps -/

section
variable [Labels] {p : Std.Rco Int64}

theorem resolve_call {i : Instr} {d : Decoded} (h : resolve p i = some d) (c : isCall i = true) :
    ∃ z w t, d = .instr (.regular z w (.call t)) := by
  unfold isCall at c
  split at c
  · rename_i z w t
    unfold resolve at h
    split at h
    · cases t <;> cases h
      exact ⟨_, _, _, rfl⟩
    · cases h
  · cases c

theorem resolve_ret {i : Instr} {z w : Width} (h : resolve p i = some (.instr (.regular z w .ret))) :
    isRet i = true := by
  cases i with
  | avx => cases h
  | regular z' w' op =>
    unfold resolve at h
    split at h
    · cases op <;> dsimp only [numOperation, Option.map] at h <;> first | rfl | (cases h; done) | skip
      all_goals first
        | (rename_i t; cases t <;> cases h; done)
        | (split at h <;> cases h; done)
    · cases h

end

/-! ## Instructions begin where the decoder arrives -/

theorem boundary_of_walk {L : Labels} {s : Section} : ∀ {ds : Program} {o o' : Nat}, Boundary s o →
    (∀ d ∈ ds, isCodeDir d = true) → @walk L s o ds = some o' → o' ≤ s.size → Boundary s o'
  | [], _, _, b, _, h, _ => Option.some.inj h ▸ b
  | d :: ds, o, o', b, code, h, le => by
    obtain ⟨o1, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (@Bytes.step L s o d).bind _ = some o' from h)
    have rest := fun b => boundary_of_walk (o := o1) b (fun d hd => code d (List.mem_cons_of_mem _ hd)) h2 le
    have le' := @walk_le L s _ _ _ h2
    have c := code d List.mem_cons_self
    cases d with
    | label l => obtain ⟨rfl, -⟩ := @step_label L s _ _ _ h1; exact rest b
    | instr i =>
      obtain ⟨d, n, dec, -, rfl⟩ := @step_instr L s _ _ _ h1
      have := (decode_pos dec).1
      exact rest (.next b (by omega) dec)
    | _ => exact nomatch c

/-! ## The layout of the bytes -/

/-- **The layout is the one of the bytes.** -/
structure Laid (Λ : Layer f code ro) (rest : Program) [W : WellFormedLayout (Start.code ++ rest)] : Prop where
  base : W.start = Int64.ofNat Λ.start.addr
  total : Λ.start.addr + (Start.code ++ rest).toExecutable.sizeBefore (Start.code ++ rest).length =
    Λ.textRo.addr + Λ.textRo.filesz
  parts : ∀ p ∈ Λ.pStart :: Λ.rest, ∃ K, PartAt Λ.labels (Start.code ++ rest) W.toLayout p K
  first : PartAt Λ.labels (Start.code ++ rest) W.toLayout Λ.pStart 0
  cases : ∀ (k : Nat) (d : Directive), (Start.code ++ rest)[k]? = some d → (∃ n, d = gapDir n) ∨
    ∃ p ∈ Λ.pStart :: Λ.rest, ∃ K, PartAt Λ.labels (Start.code ++ rest) W.toLayout p K ∧ K ≤ k ∧
      k < K + p.ds.length
  placed : Placed Λ.labels (Start.code ++ rest) f.sections

/-- The layout that Doppio makes from the bytes is one. -/
theorem laid_of_chain (Λ : Layer f code ro) (C : Chain Λ.labels f.sections Λ.pStart Λ.rest) :
    @Laid f code ro Λ (Doppio.Bytes.chain Λ.pStart.hi Λ.rest) C.wfl := by
  letI := C.wfl
  have rest := C.rest
  have fits := C.fits
  refine @Laid.mk f code ro Λ (Doppio.Bytes.chain Λ.pStart.hi Λ.rest) C.wfl rfl ?_ (fun p hp => C.parts hp) C.part0
    (fun k d hd => C.index_cases hd) C.placed
  have e : (Start.code ++ Doppio.Bytes.chain Λ.pStart.hi Λ.rest).length =
      Λ.pStart.ds.length + (Doppio.Bytes.chain Λ.pStart.hi Λ.rest).length := List.length_append
  have lohi := C.lohi0
  have lo : Λ.pStart.lo = Λ.start.addr := rfl
  have hi : chainEnd Λ.pStart.hi Λ.rest = Λ.textRo.addr + Λ.textRo.filesz := rfl
  rw [e]
  have size := rest.2.2.1
  have le := rest.2.2.2
  refine (congrArg (Λ.start.addr + ·) size).trans ?_
  show Λ.start.addr + (chainEnd Λ.pStart.hi Λ.rest - Λ.pStart.lo) = _
  omega

namespace Laid
variable {Λ : Layer f code ro} {rest : Program} [W : WellFormedLayout (Start.code ++ rest)] (P : Laid Λ rest)
include P

theorem startLe : Λ.os + 49 = Λ.start.filesz :=
  (walk_data (L := Λ.labels) (ds := osPart) (by decide) Λ.os_holds).symm

theorem before_le (k : Nat) :
    Λ.start.addr + (Start.code ++ rest).toExecutable.sizeBefore k ≤ Λ.textRo.addr + Λ.textRo.filesz := by
  have := P.total
  by_cases hk : k ≤ (Start.code ++ rest).length
  · have := (Start.code ++ rest).toExecutable.sizeBefore_mono hk
    omega
  · have all : ∀ n, (Start.code ++ rest).length ≤ n → (Start.code ++ rest).toExecutable.sizeBefore n =
        (((Start.code ++ rest).toExecutable.program).map (·.size)).sum := by
      intro n hn
      unfold Kraken.Executable.sizeBefore
      rw [List.take_of_length_le (by simpa [Layout.apply] using hn)]
    rw [all _ (Nat.le_refl _), ← all k (by omega)] at this
    omega

theorem addr_eq (k : Nat) : (Start.code ++ rest).toExecutable.addrOf k =
    Int64.ofNat (Λ.start.addr + (Start.code ++ rest).toExecutable.sizeBefore k) := by
  show W.start + _ = _
  rw [P.base, ← Int64.ofNat_add]

theorem addr_nat (k : Nat) : ((Start.code ++ rest).toExecutable.addrOf k).toBitVec.toNat =
    Λ.start.addr + (Start.code ++ rest).toExecutable.sizeBefore k := by
  have := P.before_le k
  have := Λ.order
  rw [P.addr_eq, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The directive `i` of a part, at the offset `oi` of its section: where it is in the program. -/
theorem place {p : Part} {K i oi : Nat} (h : PartAt Λ.labels (Start.code ++ rest) W.toLayout p K)
    (hp : p.s.addr + p.o' < 2 ^ 64) (hi : i ≤ p.ds.length)
    (h1 : @walk Λ.labels p.s p.o (p.ds.take i) = some oi) :
    Λ.start.addr + (Start.code ++ rest).toExecutable.sizeBefore (K + i) = p.s.addr + oi := by
  rw [← P.addr_nat, h.seg.addr h.addr hi h1]
  refine at_toNat ?_
  obtain ⟨o₂, h4, h5⟩ := @walk_take Λ.labels p.s _ _ _ h.seg.holds i
  obtain rfl : o₂ = oi := Option.some.inj (h4.symm.trans h1)
  have := @walk_le Λ.labels p.s _ _ _ h5
  omega

omit P W in
/-- The bounds of the five parts. -/
theorem part_fits {p : Part} (hp : p ∈ Λ.pStart :: Λ.rest) : p.s.addr + p.o' < 2 ^ 64 := by
  have order := Λ.order
  have le := Λ.os_le
  rcases Λ.mem_parts hp with rfl | rfl | rfl | rfl | rfl
  · show Λ.start.addr + Λ.os < _; omega
  · show Λ.start.addr + Λ.start.filesz < _; omega
  · show Λ.startRo.addr + Λ.startRo.filesz < _; omega
  · show Λ.text.addr + Λ.text.filesz < _; omega
  · show Λ.textRo.addr + Λ.textRo.filesz < _; omega

omit P W in
theorem start_dirs : ∀ d ∈ Start.code, isCodeDir d = true := List.all_eq_true.mp (by decide +kernel)

/-- **The instruction `k` of the program**, as the decoder reads it from its section. -/
theorem instr {k : Nat} {i : Instr} (hd : (Start.code ++ rest)[k]? = some (.instr i)) :
    ∃ p K j o d n, (p = Λ.pStart ∨ p = Λ.pText) ∧ PartAt Λ.labels (Start.code ++ rest) W.toLayout p K ∧
      k = K + j ∧ p.ds[j]? = some (.instr i) ∧ decode (p.s.bytes o 15) = some (d, n) ∧
      @resolve Λ.labels ⟨p.s.at o, p.s.at (o + n)⟩ i = some d ∧ o + n ≤ p.o' ∧ Boundary p.s o ∧
      Λ.start.addr + (Start.code ++ rest).toExecutable.sizeBefore k = p.s.addr + o ∧
      Λ.start.addr + (Start.code ++ rest).toExecutable.sizeBefore (k + 1) = p.s.addr + (o + n) ∧ W.size k = n := by
  rcases P.cases k _ hd with ⟨n, h⟩ | ⟨p, hp, K, hK, h1, h2⟩
  · exact nomatch h
  obtain ⟨j, rfl⟩ : ∃ j, k = K + j := ⟨k - K, by omega⟩
  have hj : j < p.ds.length := by omega
  have hd' : p.ds[j]? = some (.instr i) := (hK.seg.sits j hj).symm.trans hd
  have fits := part_fits hp
  have which : (p = Λ.pStart ∨ p = Λ.pText) := by
    have no : ∀ {ds : Program}, (ds.all fun d => !isInstrDir d) = true → ds[j]? ≠ some (.instr i) :=
      fun h e => nomatch no_instr h _ (List.mem_of_getElem? e)
    rcases Λ.mem_parts hp with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact (no os_data hd').elim
    · exact (no start_ro_data hd').elim
    · exact .inr rfl
    · exact nomatch List.all_eq_true.mp Λ.ro_dirs _ (List.mem_of_getElem? hd')
  obtain ⟨o, o', w1, w2, w3⟩ := @walk_at Λ.labels p.s _ _ _ hK.seg.holds _ _ hd'
  obtain ⟨d, n, dec, res, rfl⟩ := @step_instr Λ.labels p.s _ _ _ w2
  have a := P.place hK fits (Nat.le_of_lt hj) w1
  have b0 := P.place hK fits hj w3
  have b : Λ.start.addr + (Start.code ++ rest).toExecutable.sizeBefore (K + j + 1) = p.s.addr + (o + n) := b0
  have size := before_succ hd
  have le : o + n ≤ p.o' := by
    obtain ⟨o₂, h4, h5⟩ := @walk_take Λ.labels p.s _ _ _ hK.seg.holds (j + 1)
    obtain rfl : o₂ = o + n := Option.some.inj (h4.symm.trans w3)
    exact @walk_le Λ.labels p.s _ _ _ h5
  refine ⟨p, K, j, o, d, n, which, hK, rfl, hd', dec, res, le, ?_, a, b, by omega⟩
  have zero : p.o = 0 := by rcases which with rfl | rfl <;> rfl
  have dirs : ∀ d ∈ p.ds, isCodeDir d = true := by
    rcases which with rfl | rfl
    · exact start_dirs
    · exact List.all_eq_true.mp Λ.code_dirs
  have whole : p.o' ≤ p.s.size := by
    rcases which with rfl | rfl
    · exact Λ.os_le
    · exact Nat.le_refl _
  exact boundary_of_walk (by rw [zero]; exact .front) (fun d hd => dirs d (List.mem_of_mem_take hd)) w1 (by omega)

end Laid
end Agree.Along
