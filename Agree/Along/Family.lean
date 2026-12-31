module

public import Agree.Along.Twin
import all Doppio.Start.Text

/-!
# The copies of the program with one address moved away

For each instruction, and for each routine of the system calls, that does not begin directly after a call, there is
a layout in which nothing begins at its address: the address, and the one-byte instructions behind it, are moved up by
one byte. All other addresses stay (`Laid.family`).
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open Doppio Doppio.Bytes
open Agree.Decode (Boundary)
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start

variable {f : File} {code ro : Program}

theorem least {A : Nat → Prop} (h : ∃ m, A m) : ∃ m, A m ∧ ∀ k, k < m → ¬ A k := by
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases less : ∃ k, k < m ∧ A k
    · obtain ⟨k, lt, hk⟩ := less
      exact ih k lt hk
    · exact ⟨m, hm, fun k lt hk => less ⟨k, lt, hk⟩⟩

/-- If every instruction of a walk is one byte long, the last one is at the last byte. -/
theorem short_end {L : Labels} {s : Section} : ∀ {ds : Program} {o o' : Nat}, @walk L s o ds = some o' →
    (∀ d ∈ ds, isCodeDir d = true) → o < o' →
    (∀ (j oj : Nat) (i : Instr) (d : Decoded) (n : Nat), ds[j]? = some (.instr i) →
      @walk L s o (ds.take j) = some oj → decode (s.bytes oj 15) = some (d, n) → n ≤ 1) →
    ∃ d, decode (s.bytes (o' - 1) 15) = some (d, 1)
  | [], _, _, h, _, lt, _ => absurd (Option.some.inj h) (Nat.ne_of_lt lt)
  | d :: ds, o, o', h, code, lt, short => by
    obtain ⟨o1, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (@Bytes.step L s o d).bind _ = some o' from h)
    have rest := fun lt => short_end (o := o1) h2 (fun d hd => code d (List.mem_cons_of_mem _ hd)) lt
      fun j oj i d' n hd hw => short (j + 1) oj i d' n (by simpa using hd) (by
        show (@Bytes.step L s o d).bind _ = _
        rw [h1]
        exact hw)
    have c := code d List.mem_cons_self
    cases d with
    | label l => obtain ⟨rfl, -⟩ := @step_label L s _ _ _ h1; exact rest lt
    | instr i =>
      obtain ⟨d, n, dec, -, rfl⟩ := @step_instr L s _ _ _ h1
      have pos := (decode_pos dec).1
      have le := short 0 o i d n rfl rfl dec
      obtain rfl : n = 1 := by omega
      by_cases more : o + 1 < o'
      · exact rest more
      · have := @walk_le L s _ _ _ h2
        obtain rfl : o' = o + 1 := by omega
        exact ⟨d, dec⟩
    | _ => exact nomatch c

set_option maxRecDepth 100000 in
/-- The start code ends with a call. -/
theorem last_call : ∃ i, Start.code[Start.code.length - 1]? = some (.instr i) ∧ isCall i = true ∧
    0 < Start.code.length := by
  have h : (match Start.code[Start.code.length - 1]? with | some (.instr i) => isCall i | _ => false) = true ∧
      0 < Start.code.length := by decide +kernel
  obtain ⟨h, pos⟩ := h
  split at h
  · rename_i i hi; exact ⟨i, hi, h, pos⟩
  · cases h

/-- **A set of offsets that may move**: no address after a call, and nothing of the two tables. -/
structure Fine (Λ : Layer f code ro) (rest : Program) [W : WellFormedLayout (Start.code ++ rest)]
    (S : Nat → Bool) : Prop where
  movable : Movable S Start.code rest
  calls : ∀ (k : Nat) (i : Instr), (Start.code ++ rest)[k]? = some (.instr i) → isCall i = true →
    S ((Start.code ++ rest).toExecutable.sizeBefore (k + 1)) = false
  tables : ∀ n, S n = true → ¬ DataAt Λ (Λ.start.addr + n)

/-- The program with the offsets `S` moved. -/
@[reducible] def twin {Λ : Layer f code ro} {rest : Program} [W : WellFormedLayout (Start.code ++ rest)]
    (t : {S // Fine Λ rest S}) : Host := @host (newRest t.1 Start.code rest) t.2.movable.layout

namespace Laid
variable {Λ : Layer f code ro} {rest : Program} [W : WellFormedLayout (Start.code ++ rest)] (P : Laid Λ rest)
include P

set_option quotPrecheck false in
/-- Where the directive `k` begins, counted from the start of the program. -/
local notation "offset" => (Start.code ++ rest).toExecutable.sizeBefore

/-- The end of the routine's label and the block of its bytes. -/
theorem routine (c : OsCall) : ∃ K arr, (Start.code ++ rest)[K]? = some (.label c.name) ∧
    (Start.code ++ rest)[K + 1]? = some (.byteArray arr) ∧ 1 < arr.size ∧
    offset K = Λ.os + osOffset c := by
  obtain ⟨K, hK⟩ := P.parts Λ.pOs (by simp [Layer.rest])
  have fits := part_fits (Λ := Λ) (p := Λ.pOs) (by simp [Layer.rest])
  have go : ∀ (i : Nat) (arr : ByteArray), osPart[i]? = some (.label c.name) →
      osPart[i + 1]? = some (.byteArray arr) → 1 < arr.size → ((osPart.take i).map minSize).sum = osOffset c →
      ∃ K arr, (Start.code ++ rest)[K]? = some (.label c.name) ∧
        (Start.code ++ rest)[K + 1]? = some (.byteArray arr) ∧ 1 < arr.size ∧
        offset K = Λ.os + osOffset c := by
    intro i arr h1 h2 h3 h4
    have lt : i + 1 < osPart.length := (List.getElem?_eq_some_iff.mp h2).1
    refine ⟨K + i, arr, (hK.seg.sits i (by show i < osPart.length; omega)).trans h1, (hK.seg.sits (i + 1) lt).trans h2,
      h3, ?_⟩
    obtain ⟨oi, w, -⟩ := @walk_take Λ.labels Λ.pOs.s _ _ _ hK.seg.holds i
    have a := P.place hK fits (by show i ≤ osPart.length; omega) w
    have b := walk_data (L := Λ.labels) (fun d hd => no_instr os_data d (List.mem_of_mem_take hd)) w
    have e : (List.map minSize (List.take i Λ.pOs.ds)).sum = osOffset c := h4
    have e' : Λ.pOs.o = Λ.os := rfl
    have e'' : Λ.pOs.s.addr = Λ.start.addr := rfl
    omega
  cases c
  · exact go 0 _ rfl rfl (by decide) rfl
  · exact go 2 _ rfl rfl (by decide) rfl
  · exact go 4 _ rfl rfl (by decide) rfl
  · exact go 6 _ rfl rfl (by decide) rfl
  · exact go 8 _ rfl rfl (by decide) rfl
  · exact go 10 _ rfl rfl (by decide) rfl

theorem shape : Shape (host rest) where
  noFill := P.placed.noFill
  routine c := by
    obtain ⟨K, arr, h1, h2, h3, -⟩ := P.routine c
    exact ⟨K, arr, h1, h2, by omega⟩

/-- What a set of offsets needs to be fine. -/
theorem fine_of {S : Nat → Bool} (tables : ∀ n, S n = true → ¬ DataAt Λ (Λ.start.addr + n))
    (calls : ∀ (k : Nat) (i : Instr), (Start.code ++ rest)[k]? = some (.instr i) → isCall i = true →
      S (offset (k + 1)) = false)
    (instr : ∀ (k : Nat) (i : Instr), (Start.code ++ rest)[k]? = some (.instr i) →
      S (offset k) = true →
        S (offset (k + 1)) = true ∨ 2 ≤ W.size k) : Fine Λ rest S := by
  have no : ∀ n, DataAt Λ (Λ.start.addr + n) → S n = false := fun n h =>
    Bool.eq_false_iff.mpr fun t => tables n t h
  refine ⟨⟨P.placed.noFill, start_dirs, fun k n e hd => ?_, instr,
    no _ (.inr (.inr (by rw [P.total]; omega)))⟩, calls, tables⟩
  rcases P.cases k _ hd with ⟨n, h⟩ | ⟨p, hp, K, hK, h1, h2⟩
  · exact nomatch h
  obtain ⟨j, rfl⟩ : ∃ j, k = K + j := ⟨k - K, by omega⟩
  have hj : j < p.ds.length := by omega
  have hd' : p.ds[j]? = some (.word n e) := (hK.seg.sits j hj).symm.trans hd
  have fits := part_fits hp
  obtain ⟨o, o', w1, w2, w3⟩ := @walk_at Λ.labels p.s _ _ _ hK.seg.holds _ _ hd'
  have a := P.place hK fits (Nat.le_of_lt hj) w1
  have b := P.place hK fits hj w3
  have le1 := @walk_le Λ.labels p.s _ _ _ w1
  have le2 := @step_le Λ.labels p.s _ _ _ w2
  have le3 : o' ≤ p.o' := by
    obtain ⟨o₂, h4, h5⟩ := @walk_take Λ.labels p.s _ _ _ hK.seg.holds (j + 1)
    obtain rfl : o₂ = o' := Option.some.inj (h4.symm.trans w3)
    exact @walk_le Λ.labels p.s _ _ _ h5
  have both : ∀ x, o ≤ x → x ≤ o' → DataAt Λ (p.s.addr + x) := by
    intro x h1 h2
    rcases Λ.mem_parts hp with rfl | rfl | rfl | rfl | rfl
    · exact nomatch start_dirs _ (List.mem_of_getElem? hd')
    · exact absurd (List.mem_of_getElem? hd') (by simp [Layer.pOs, osPart])
    · exact .inl ⟨by show _ ≤ Λ.startRo.addr + x; omega,
        by show Λ.startRo.addr + x ≤ _; have : Λ.pStartRo.o' = Λ.startRo.filesz := rfl; omega⟩
    · exact nomatch List.all_eq_true.mp Λ.code_dirs _ (List.mem_of_getElem? hd')
    · exact .inr <| .inr ⟨by show _ ≤ Λ.textRo.addr + x; omega,
        by show Λ.textRo.addr + x ≤ _; have : Λ.pTextRo.o' = Λ.textRo.filesz := rfl; omega⟩
  have b' : Λ.start.addr + offset (K + j + 1) = p.s.addr + o' := b
  rw [no _ (by rw [a]; exact both _ (Nat.le_refl _) le2), no _ (by rw [b']; exact both _ le2 (Nat.le_refl _))]

/-- **From an instruction on, the first that is longer than one byte**, in the same section. -/
theorem long {F : Kraken.Label → Bool} (R : Regular Λ F) {k0 : Nat} {i : Instr}
    (hd : (Start.code ++ rest)[k0]? = some (.instr i)) : ∃ m, k0 ≤ m ∧ m < (Start.code ++ rest).length ∧
      2 ≤ W.size m ∧ (∀ k, k0 ≤ k → k < m → W.size k ≤ 1) ∧
      ∀ n, offset k0 ≤ n → n ≤ offset m →
        ¬ DataAt Λ (Λ.start.addr + n) := by
  obtain ⟨p, K, j, o, d, n, which, hK, rfl, hd', dec, res, le, -, a, -, size⟩ := P.instr hd
  have hj : j < p.ds.length := (List.getElem?_eq_some_iff.mp hd').1
  have dirs : ∀ d ∈ p.ds, isCodeDir d = true := by
    rcases which with rfl | rfl
    · exact start_dirs
    · exact List.all_eq_true.mp Λ.code_dirs
  have hp : p ∈ Λ.pStart :: Λ.rest := by rcases which with rfl | rfl <;> simp [Layer.rest]
  have fits := part_fits hp
  have bounds : ∀ n, p.s.addr ≤ Λ.start.addr + n → Λ.start.addr + n < p.s.addr + p.o' →
      ¬ DataAt Λ (Λ.start.addr + n) := by
    intro n h1 h2
    have order := Λ.order
    have ole := Λ.os_le
    rcases which with rfl | rfl
    · have e1 : Λ.pStart.s.addr = Λ.start.addr := rfl
      have e2 : Λ.pStart.o' = Λ.os := rfl
      unfold DataAt
      omega
    · have e1 : Λ.pText.s.addr = Λ.text.addr := rfl
      have e2 : Λ.pText.o' = Λ.text.filesz := rfl
      unfold DataAt
      omega
  have ex : ∃ m, K + j ≤ m ∧ m < K + p.ds.length ∧ 2 ≤ W.size m := by
    refine Classical.byContradiction fun no => ?_
    have small : ∀ m, K + j ≤ m → m < K + p.ds.length → W.size m ≤ 1 := fun m h1 h2 =>
      Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => no ⟨m, h1, h2, h⟩)
    obtain ⟨o₂, h4, h5⟩ := @walk_take Λ.labels p.s _ _ _ hK.seg.holds j
    obtain ⟨o₃, o₄, w1, w2, w3⟩ := @walk_at Λ.labels p.s _ _ _ hK.seg.holds _ _ hd'
    obtain rfl : o₂ = o₃ := Option.some.inj (h4.symm.trans w1)
    have b := P.place hK fits (Nat.le_of_lt hj) h4
    obtain rfl : o₂ = o := by omega
    have pos := (decode_pos dec).1
    obtain ⟨d, e⟩ := short_end h5 (fun d hd => dirs d (List.mem_of_mem_drop hd)) (by omega)
      fun t ot i' d' n' hi hw hdec => by
        rw [List.getElem?_drop] at hi
        have ht : j + t < p.ds.length := (List.getElem?_eq_some_iff.mp hi).1
        obtain ⟨o₅, o₆, w1', w2', w3'⟩ := @walk_at Λ.labels p.s _ _ _ hK.seg.holds _ _ hi
        have : @walk Λ.labels p.s p.o (p.ds.take (j + t)) = some ot := by
          rw [List.take_add, @walk_append Λ.labels, h4]
          exact hw
        obtain rfl : o₅ = ot := Option.some.inj (w1'.symm.trans this)
        obtain ⟨d₇, n₇, dec₇, -, rfl⟩ := @step_instr Λ.labels p.s _ _ _ w2'
        rw [hdec] at dec₇
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj dec₇)
        have size := (hK.seg.size_at hi w1' w2').1
        have := small (K + (j + t)) (by omega) (by omega)
        have e : W.toLayout.size (K + (j + t)) = o₅ + n' - o₅ := size
        omega
    rcases which with rfl | rfl
    · exact R.startEnd d e
    · exact R.textEnd d e
  obtain ⟨m, ⟨h1, h2, h3⟩, least⟩ := least ex
  obtain ⟨t, rfl⟩ : ∃ t, m = K + t := ⟨m - K, by omega⟩
  obtain ⟨ot, h4, h5⟩ := @walk_take Λ.labels p.s _ _ _ hK.seg.holds t
  have b := P.place hK fits (by omega) h4
  have at_ := hK.seg.sits t (by omega)
  rw [List.getElem?_eq_getElem (show t < p.ds.length by omega)] at at_
  have inside : K + t < (Start.code ++ rest).length := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨ou, h6, h7⟩ := @walk_take Λ.labels p.s _ _ _ hK.seg.holds (t + 1)
  have b0 := P.place hK fits (by omega) h6
  have b' : Λ.start.addr + offset (K + t + 1) = p.s.addr + ou := b0
  have step := before_succ at_
  have le' := @walk_le Λ.labels p.s _ _ _ h7
  refine ⟨K + t, h1, inside, h3, fun k g1 g2 => ?_, fun n g1 g2 => bounds n (by omega) (by omega)⟩
  exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => least k g2 ⟨g1, by omega, h⟩)

/-- **An address that moves away is no place of the copy.** -/
theorem nowhere (t : {S // Fine Λ rest S}) {a : Nat} (ha : t.1 a = true) (below : ∀ b, b + 1 = a → t.1 b = false)
    (small : a < 2 ^ 64) : ¬ Place (twin t) (W.start + Int64.ofNat a) := by
  have key : ∀ k, k ≤ (Start.code ++ rest).length →
      W.start + Int64.ofNat a ≠ moved t.1 W.start ((Start.code ++ rest).toExecutable.addrOf k) := by
    intro k hk e
    have lt := before_lt (X := Start.code) (rest := rest) k hk
    have g : moved t.1 W.start ((Start.code ++ rest).toExecutable.addrOf k) =
        W.start + Int64.ofNat (up t.1 (offset k)) := moved_at _ _ lt
    rw [g] at e
    have le := up_mono t.1 ((Start.code ++ rest).toExecutable.sizeBefore_mono hk)
    rw [up_of t.2.movable.last] at le
    have all := before_lt (X := Start.code) (rest := rest) _ (Nat.le_refl _)
    have e := congrArg (fun x : Int64 => (x - W.start).toBitVec.toNat) e
    rw [Int64.add_comm, Int64.add_sub_cancel, Int64.add_comm W.start, Int64.add_sub_cancel, Int64.toBitVec_ofNat',
      Int64.toBitVec_ofNat', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (by omega)] at e
    unfold up at e
    cases s : t.1 (offset k) with
    | true =>
      rw [s] at e
      have := below _ e.symm
      rw [s] at this
      cases this
    | false =>
      rw [s] at e
      have e : a = offset k := e
      rw [← e, ha] at s
      cases s
  rintro (⟨k, i, hd, e⟩ | ⟨c, e⟩)
  · have hd' := t.2.movable.instr_iff.mp hd
    have lt := (List.getElem?_eq_some_iff.mp hd').1
    rw [show (twin t).prog.toExecutable.addrOf k = _ from t.2.movable.addr (Nat.le_of_lt lt)] at e
    exact key k (Nat.le_of_lt lt) e
  · obtain ⟨K, arr, h1, -⟩ := P.routine c
    have lt := (List.getElem?_eq_some_iff.mp h1).1
    have e' : @entry (twin t) c = moved t.1 W.start ((Start.code ++ rest).toExecutable.addrOf K) :=
      (label_at! (W := t.2.movable.layout) (t.2.movable.label_iff.mpr h1)).trans (t.2.movable.addr (Nat.le_of_lt lt))
    exact key K (Nat.le_of_lt lt) (e.trans e')

/-- No call is one byte long. -/
theorem call_size {F : Kraken.Label → Bool} (R : Regular Λ F) {k : Nat} {i : Instr}
    (hd : (Start.code ++ rest)[k]? = some (.instr i)) (call : isCall i = true) : 2 ≤ W.size k := by
  obtain ⟨p, K, j, o, d, n, which, hK, rfl, hd', dec, res, le, start, a, -, size⟩ := P.instr hd
  obtain ⟨z, w, t, rfl⟩ := @resolve_call Λ.labels _ _ _ res call
  have pos := (decode_pos dec).1
  rw [size]
  rcases which with rfl | rfl
  · exact R.calls _ (by simp [Layer.pStart]) o n z w t start (by
      have : Λ.pStart.o' ≤ (Λ.start.section f).size := Λ.os_le
      show o < (Λ.start.section f).size
      omega) dec
  · exact R.calls _ (by simp [Layer.pText]) o n z w t start (by
      have : Λ.pText.o' = (Λ.text.section f).size := rfl
      show o < (Λ.text.section f).size
      omega) dec

/-- **For an instruction that is not after a call there is a copy that has nothing at its address.** The offsets from
the instruction to the next one that is longer than a byte move up. -/
theorem apart_instr {F : Kraken.Label → Bool} (R : Regular Λ F) {k0 : Nat} {i : Instr}
    (hd : (Start.code ++ rest)[k0]? = some (.instr i))
    (no : ¬ AfterCall (host rest) ((Start.code ++ rest).toExecutable.addrOf k0)) :
    ∃ t : {S // Fine Λ rest S}, ¬ Place (twin t) ((Start.code ++ rest).toExecutable.addrOf k0) := by
  obtain ⟨m, le, lt, two, one, tables⟩ := P.long R hd
  have mono := fun {a b : Nat} (h : a ≤ b) => (Start.code ++ rest).toExecutable.sizeBefore_mono h
  have next := before_succ (List.getElem?_eq_getElem lt)
  let S : Nat → Bool := fun n => decide (offset k0 ≤ n ∧ n ≤ offset m)
  have fine : Fine Λ rest S := by
    refine P.fine_of (fun n h => ?_) (fun k i' hk call => ?_) fun k i' hk h => ?_
    · have := of_decide_eq_true h
      exact tables n this.1 this.2
    · refine decide_eq_false fun h => ?_
      have big := P.call_size R hk call
      have step := before_succ hk
      by_cases g1 : k0 ≤ k
      · by_cases g2 : k < m
        · have := one k g1 g2; omega
        · have := mono (show m + 1 ≤ k + 1 by omega); omega
      · have := mono (show k + 1 ≤ k0 by omega)
        refine no ⟨k, i', hk, call, ?_⟩
        show (Start.code ++ rest).toExecutable.addrOf k0 = (Start.code ++ rest).toExecutable.addrOf (k + 1)
        rw [P.addr_eq, P.addr_eq, show offset k0 = offset (k + 1) by omega]
    · have h := of_decide_eq_true h
      have step := before_succ hk
      have pos := size_instr hk
      have g1 : k0 ≤ k := Nat.le_of_not_lt fun l => by have := mono (show k + 1 ≤ k0 from l); omega
      have g2 : k ≤ m := Nat.le_of_not_lt fun l => by have := mono (show m + 1 ≤ k from l); omega
      rcases Nat.eq_or_lt_of_le g2 with rfl | g2
      · exact .inr two
      · refine .inl (decide_eq_true ⟨by omega, mono g2⟩)
  refine ⟨⟨S, fine⟩, ?_⟩
  refine P.nowhere ⟨S, fine⟩ (a := offset k0)
    (decide_eq_true ⟨Nat.le_refl _, mono le⟩) (fun b hb => decide_eq_false (by omega)) (before_lt (rest := rest) k0 ?_)
  exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1

/-- **The same for a routine of the system calls.** The routines are 8 bytes apart. The first is directly after a
call, and the others move together. -/
theorem apart_routine {c : OsCall} (no : ¬ AfterCall (host rest) (@entry (host rest) c)) :
    ∃ t : {S // Fine Λ rest S}, ¬ Place (twin t) (@entry (host rest) c) := by
  obtain ⟨K, arr, h1, h2, -, off⟩ := P.routine c
  have ltK := (List.getElem?_eq_some_iff.mp h1).1
  have at_ : @entry (host rest) c = (Start.code ++ rest).toExecutable.addrOf K := label_at! h1
  have filesz := P.startLe
  have order := Λ.order
  rw [at_] at no ⊢
  by_cases hc : c = .openat
  · -- the first routine is directly after the call of the last
    subst hc
    refine absurd ⟨Start.code.length - 1, ?_⟩ no
    have last : ∃ i, Start.code[Start.code.length - 1]? = some (.instr i) ∧ isCall i = true ∧
        0 < Start.code.length := last_call
    obtain ⟨i, hi, call, pos⟩ := last
    refine ⟨i, (List.getElem?_append_left (by omega)).trans hi, call, ?_⟩
    show (Start.code ++ rest).toExecutable.addrOf K = (Start.code ++ rest).toExecutable.addrOf _
    have a := P.place P.first (part_fits (Λ := Λ) (p := Λ.pStart) (by simp)) (Nat.le_refl _)
      (oi := Λ.os) (by rw [List.take_length]; exact Λ.start_holds)
    have a : Λ.start.addr + offset (0 + Start.code.length) = Λ.start.addr + Λ.os := a
    rw [P.addr_eq, P.addr_eq, show Start.code.length - 1 + 1 = 0 + Start.code.length by omega, a, off]
    rfl
  · have away : ∀ (k : Nat) (i : Instr), (Start.code ++ rest)[k]? = some (.instr i) →
        offset (k + 1) ≤ Λ.os ∨ Λ.os + 49 < offset k := by
      intro k i hk
      obtain ⟨p, K, j, o, d, n, which, -, -, -, -, -, le, -, a, b, -⟩ := P.instr hk
      rcases which with rfl | rfl
      · have e : Λ.pStart.s.addr = Λ.start.addr := rfl
        have e' : Λ.pStart.o' = Λ.os := rfl
        omega
      · have e : Λ.pText.s.addr = Λ.text.addr := rfl
        omega
    let S : Nat → Bool := fun n => decide (Λ.os + 8 ≤ n ∧ n ≤ Λ.os + 40 ∧ (n - Λ.os) % 8 = 0)
    have fine : Fine Λ rest S := by
      refine P.fine_of (fun n h => ?_) (fun k i' hk call => decide_eq_false ?_) fun k i' hk h => ?_
      · have := of_decide_eq_true h
        unfold DataAt
        omega
      · have := away k i' hk
        have := (Start.code ++ rest).toExecutable.sizeBefore_mono (show k ≤ k + 1 by omega)
        omega
      · have h := of_decide_eq_true h
        have := away k i' hk
        have := (Start.code ++ rest).toExecutable.sizeBefore_mono (show k ≤ k + 1 by omega)
        omega
    have eight : 8 ≤ osOffset c ∧ osOffset c ≤ 40 ∧ osOffset c % 8 = 0 := by
      cases c <;> first | exact absurd rfl hc | decide
    refine ⟨⟨S, fine⟩, ?_⟩
    exact P.nowhere ⟨S, fine⟩ (a := offset K)
      (decide_eq_true (by omega)) (fun b hb => decide_eq_false (by omega))
      (before_lt (rest := rest) K (Nat.le_of_lt ltK))

/-- **The copies, together.** -/
theorem family {F : Kraken.Label → Bool} (R : Regular Λ F) :
    Family (host rest) (fun t : {S // Fine Λ rest S} => twin t) (fun t => moved t.1 W.start) F where
  base := P.shape
  shape t := by
    have M := t.2.movable
    refine ⟨fun k d hd => ?_, fun c => ?_⟩
    · have hd : (Start.code ++ newRest t.1 Start.code rest)[k]? = some d := hd
      rw [M.get] at hd
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp hd
      rw [fill_isFill]
      exact P.placed.noFill k d' hd'
    · obtain ⟨K, arr, h1, h2, h3, -⟩ := P.routine c
      have step := before_succ h2
      rw [size_array h2] at step
      have two : 0 < newSize t.1 Start.code rest (K + 1) := by
        unfold newSize up
        have := Bool.toNat_le (t.1 (offset (K + 1)))
        omega
      have h2' := M.get (K + 1)
      rw [h2] at h2'
      by_cases same : newSize t.1 Start.code rest (K + 1) = arr.size
      · exact ⟨K, arr, M.label_iff.mpr h1, h2'.trans (by simp [fill, same]), by omega⟩
      · refine ⟨K, _, M.label_iff.mpr h1, h2'.trans (by simp only [Option.map_some, fill, ite_eq_right same]; rfl), ?_⟩
        show 0 < (Array.replicate _ (0 : UInt8)).size
        rw [Array.size_replicate]
        exact two
  instr t k i hd := by
    have hd : (Start.code ++ rest)[k]? = some (.instr i) := hd
    have lt := (List.getElem?_eq_some_iff.mp hd).1
    exact ⟨t.2.movable.instr_iff.mpr hd, t.2.movable.addr (Nat.le_of_lt lt), t.2.movable.addr lt⟩
  entry t c := by
    obtain ⟨K, arr, h1, -⟩ := P.routine c
    exact t.2.movable.label (by rw [label_at h1]; rfl)
  ok k i hd := by
    obtain ⟨p, K, j, o, d, n, which, hK, rfl, hd', -⟩ := P.instr hd
    rcases which with rfl | rfl
    · exact R.startForms _ (List.mem_of_getElem? hd')
    · exact R.textForms _ (List.mem_of_getElem? hd')
  labels t k i hd l hl := t.2.movable.label ((P.placed.code k i hd).1 l hl)
  data t k i hd l hl hF := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((P.placed.code k i hd).1 l hl)
    have e : @label! (Start.code ++ rest).toExecutable.labels l = a := Kraken.Labels.label!_of_label? ha
    show moved t.1 W.start (@label! (Start.code ++ rest).toExecutable.labels l) =
      @label! (Start.code ++ rest).toExecutable.labels l
    rw [e]
    have at_ := R.data l a hF (P.placed.sub _ _ ha)
    have order := Λ.order
    have big : Λ.start.addr ≤ a.toBitVec.toNat := by unfold DataAt at at_; omega
    have n : (a - W.start).toBitVec.toNat = a.toBitVec.toNat - Λ.start.addr := by
      rw [P.base, Int64.toBitVec_sub, Int64.toBitVec_ofNat', BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := a.toBitVec.isLt
      omega
    unfold moved
    rw [n, ite_eq_right]
    intro s
    exact t.2.tables _ s (by rw [Nat.add_sub_cancel' big]; exact at_)
  fixed t v h := by
    obtain ⟨k, i, hd, call, rfl⟩ := h
    have hd : (Start.code ++ rest)[k]? = some (.instr i) := hd
    have lt := (List.getElem?_eq_some_iff.mp hd).1
    have s := t.2.calls k i hd call
    have g : moved t.1 W.start (W.start + Int64.ofNat (offset (k + 1))) =
      W.start + Int64.ofNat (up t.1 (offset (k + 1))) :=
      moved_at _ _ (before_lt (rest := rest) _ lt)
    rw [up_of s] at g
    exact g
  apart v h no := by
    rcases h with ⟨k, i, hd, rfl⟩ | ⟨c, rfl⟩
    · exact P.apart_instr R hd no
    · exact P.apart_routine no

end Laid
end Agree.Along
