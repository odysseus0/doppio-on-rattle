module

public import Bsrl.Parts
public import Bsrl.Flow

/-!
# What the sweep finds holds of `File.fetch`
-/

open Kraken.X64 Doppio Doppio.Bytes Doppio.Bytes.Binary

@[expose] public section
namespace Bsrl

theorem window_bytes {s : Section} (hw : s.file.WF) {o stop : Nat} (h : s.offset + stop + 15 ≤ s.file.size)
    {x : Nat} (hx : o ≤ x) (hs : x ≤ stop) :
    leBytes 15 ((s.window o (stop + 15 - o) >>> (8 * (x - o))) % 2 ^ 120) = s.bytes x 15 := by
  refine leBytes_eq_bytes fun j hj => ?_
  have hd : (256 : Nat) ∣ 256 ^ (15 - j) := ⟨256 ^ (15 - j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  rw [show (2 : Nat) ^ 120 = 256 ^ j * 256 ^ (15 - j) by
      rw [← Nat.pow_add, show j + (15 - j) = 15 by omega], Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (8 * (x - o)) = 256 ^ (x - o) by rw [Nat.pow_mul],
    Nat.div_div_eq_div_mul, ← Nat.pow_add, s.window_byte hw (by omega) (by omega)]
  congr 1
  omega

/-- The sweep from `x` on: every bit of the bitmap from `x` to `stop` is at an instruction for which `okAt` holds. -/
theorem sweep_sound {s : Section} (hw : s.file.WF) {o stop bits : Nat} (h : s.offset + stop + 15 ≤ s.file.size) :
    ∀ (fuel x : Nat), o ≤ x → x ≤ stop →
      sweep s.addr stop fuel (s.window o (stop + 15 - o) >>> (8 * (x - o))) (bits >>> x) x = true →
      ∀ y, x ≤ y → y < stop → bits.testBit y = true →
        ∃ d n, decode (s.bytes y 15) = some (d, n) ∧ y + n ≤ stop ∧ okAt d (s.addr + (y + n)) = true
  | 0, _, _, _, hs => by simp [sweep] at hs
  | fuel + 1, x, hox, hxs, hs => by
    intro y hxy hys hb
    simp only [sweep, force_eq] at hs
    have hne : Nat.beq x stop = false := by
      cases e : Nat.beq x stop with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true e; omega
    rw [hne, Bool.cond_false] at hs
    have hwb := window_bytes hw h hox hxs
    rw [show (2 : Nat) ^ 120 = 1329227995784915872903807060280344576 by decide] at hwb
    rw [show Nat.mod (s.window o (stop + 15 - o) >>> (8 * (x - o))) 1329227995784915872903807060280344576 =
      (s.window o (stop + 15 - o) >>> (8 * (x - o))) % 1329227995784915872903807060280344576 from rfl, hwb] at hs
    cases hdec : decode (s.bytes x 15) with
    | none => rw [hdec] at hs; simp at hs
    | some r =>
      obtain ⟨d, n⟩ := r
      have hn := (decode_pos hdec).1
      rw [hdec] at hs
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
      obtain ⟨hle, hbit, hrest⟩ := hs
      have hle : x + n ≤ stop := Nat.le_of_ble_eq_true hle
      have hlow (k : Nat) (hk : k < n) : (bits >>> x % 2 ^ n).testBit k = bits.testBit (x + k) := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hk]
      by_cases hlt : y < x + n
      · have hy := hlow (y - x) (by omega)
        rw [show x + (y - x) = y by omega, hb] at hy
        rcases hbit with h0 | ⟨h1, hok⟩
        · have h0 : bits >>> x % 2 ^ n = 0 := Nat.eq_of_beq_eq_true h0
          rw [h0] at hy; simp at hy
        · have h1 : bits >>> x % 2 ^ n = 1 := Nat.eq_of_beq_eq_true h1
          rw [h1] at hy
          have hyx : y = x := by
            have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hy
            omega
          subst hyx
          exact ⟨d, n, hdec, hle, hok⟩
      · refine sweep_sound hw h fuel (x + n) (Nat.le_trans hox (Nat.le_add_right _ _)) hle ?_ y (Nat.le_of_not_lt hlt) hys hb
        rw [show 8 * (x + n - o) = 8 * (x - o) + 8 * n by omega, Nat.shiftRight_add, Nat.shiftRight_add bits]
        exact hrest

theorem part_sound {s : Section} (hw : s.file.WF) {bits base o stop : Nat} (h : part s bits base o stop = true)
    {y : Nat} (hbo : base ≤ o) (hoy : o ≤ y) (hys : y < stop) (hb : bits.testBit (y - base) = true) :
    ∃ d n, decode (s.bytes y 15) = some (d, n) ∧ y + n ≤ stop ∧ okAt d (s.addr + (y + n)) = true := by
  simp only [part, Bool.and_eq_true] at h
  refine sweep_sound hw (o := o) (bits := bits <<< base) (Nat.le_of_ble_eq_true h.1) (stop.sub o + 1) o (Nat.le_refl _)
    (by omega) ?_ y hoy hys (by rw [Nat.testBit_shiftLeft, hb, decide_eq_true (by omega)]; rfl)
  have same : (bits <<< base) >>> o = bits >>> (o - base) := by
    conv => lhs; rw [show o = base + (o - base) by omega, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]
  rw [Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero, same]
  exact h.2

/-- In a part, one of the two bitmaps says where instructions start. -/
theorem half_of_starts {a b y : Nat} (one : b ≤ middle ∨ middle ≤ a) (low : a ≤ y) (high : y < b)
    (h : starts1 y = true) : (half a).2 ≤ a ∧ (half a).1.testBit (y - (half a).2) = true := by
  unfold starts1 at h
  unfold half
  generalize startsLow = l at h ⊢
  generalize startsHigh = r at h ⊢
  rcases one with le | le
  · have ha : Nat.blt a middle = true := by rw [Nat.blt_eq]; omega
    have hy : Nat.blt y middle = true := by rw [Nat.blt_eq]; omega
    rw [hy, Bool.cond_true] at h
    rw [ha, Bool.cond_true]
    exact ⟨Nat.zero_le _, h⟩
  · have ha : Nat.blt a middle = false := Bool.eq_false_iff.2 fun lt => by rw [Nat.blt_eq] at lt; omega
    have hy : Nat.blt y middle = false := Bool.eq_false_iff.2 fun lt => by rw [Nat.blt_eq] at lt; omega
    rw [hy, Bool.cond_false] at h
    rw [ha, Bool.cond_false]
    exact ⟨le, h⟩

/-- Cuts from `a` on: an offset between the first and the last lies in one of the parts. -/
theorem in_part : ∀ (l : List Nat) (a y : Nat), a ≤ y → y < (a :: l).getLast (by simp) →
    ∃ g ∈ (a :: l).zip l, g.1 ≤ y ∧ y < g.2
  | [], a, y, h1, h2 => by simp at h2; omega
  | b :: l, a, y, h1, h2 => by
    by_cases h : y < b
    · exact ⟨(a, b), by simp, h1, h⟩
    · obtain ⟨g, hg, hy⟩ := in_part l b y (by omega) (by simpa using h2)
      exact ⟨g, by simp only [List.zip_cons_cons, List.mem_cons]; exact .inr hg, hy⟩

theorem code_eq : binary.code = [startTextSegment, textSegment] := by decide +kernel

/-- **Every instruction start of the binary that is outside the four guards**: `File.fetch` reads an instruction there, and
each place where it can send the process other than by `ret` is in `arriveN`. -/
theorem fetch_ok {pc : Int64} (h : startN pc.toBitVec.toNat = true) :
    ∃ d next, binary.fetch pc = some (d, next) ∧ okAt d next.toBitVec.toNat = true := by
  have key (g : Segment) (o : Nat) (ho : pc.toBitVec.toNat = g.addr + o) (hg : g.addr + g.filesz < 2 ^ 63)
      (hf : (binary.code.find? fun g => g.addr ≤ pc.toBitVec.toNat && pc.toBitVec.toNat < g.addr + g.filesz) = some g)
      (hd : ∃ d n, decode ((g.section binary).bytes o 15) = some (d, n) ∧ o + n ≤ g.filesz ∧
        okAt d (g.addr + (o + n)) = true) :
      ∃ d next, binary.fetch pc = some (d, next) ∧ okAt d next.toBitVec.toNat = true := by
    obtain ⟨d, n, h1, h2, h3⟩ := hd
    have h1 : decode (binary.bytes (g.offset + (pc.toBitVec.toNat - g.addr)) 15) = some (d, n) := by
      rw [ho, Nat.add_sub_cancel_left]; exact h1
    refine ⟨d, pc + Int64.ofNat n, ?_, ?_⟩
    · unfold File.fetch
      simp only [hf, h1]
      rw [ite_eq_left (by omega)]
    · have : (pc + Int64.ofNat n).toBitVec.toNat = g.addr + (o + n) := by
        rw [Int64.toBitVec_add, BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, ho]
        omega
      rw [this]; exact h3
  unfold startN at h
  cases hc : Nat.ble 0x20000000 pc.toBitVec.toNat with
  | true =>
    have hc := Nat.le_of_ble_eq_true hc
    rw [Nat.ble_eq_true_of_le hc, Bool.cond_true, Bool.and_eq_true] at h
    have hlt : pc.toBitVec.toNat < 0x2003db2e := of_decide_eq_true (by simpa [Nat.blt_eq] using h.1)
    refine key textSegment (pc.toBitVec.toNat - 0x20000000) (by show _ = 0x20000000 + _; omega) (by decide) ?_ ?_
    · rw [code_eq, List.find?_cons_of_neg, List.find?_cons_of_pos]
      · show (decide (0x20000000 ≤ pc.toBitVec.toNat) && decide (pc.toBitVec.toNat < 0x20000000 + 252718)) = true
        simp; omega
      · show ¬ (decide (0x401000 ≤ pc.toBitVec.toNat) && decide (pc.toBitVec.toNat < 0x401000 + 890)) = true
        simp; omega
    · obtain ⟨g, hg, h1, h2⟩ := in_part cuts.tail 0 (pc.toBitVec.toNat - 0x20000000) (Nat.zero_le _)
        (by rw [show (0 :: cuts.tail).getLast (by simp) = 252718 by decide]; omega)
      have one : ∀ g ∈ cuts.zip cuts.tail, g.2 ≤ middle ∨ middle ≤ g.1 := by decide
      have ⟨base, bit⟩ := half_of_starts (one g hg) h1 h2 h.2
      obtain ⟨d, n, e1, e2, e3⟩ := part_sound (s := text) binary_wf (parts g hg) base h1 h2 bit
      have hg2 : g.2 ≤ 252718 := by
        have : ∀ g ∈ cuts.zip cuts.tail, g.2 ≤ 252718 := by decide
        exact this g hg
      exact ⟨d, n, e1, Nat.le_trans e2 hg2, e3⟩
  | false =>
    rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true] at h
    have h1 := Nat.le_of_ble_eq_true h.1
    have h2 : pc.toBitVec.toNat < 0x40137a := by simpa [Nat.blt_eq] using h.2.1
    refine key startTextSegment (pc.toBitVec.toNat - 0x401000) (by show _ = 0x401000 + _; omega) (by decide) ?_ ?_
    · rw [code_eq, List.find?_cons_of_pos]
      show (decide (0x401000 ≤ pc.toBitVec.toNat) && decide (pc.toBitVec.toNat < 0x401000 + 890)) = true
      simp; omega
    · exact part_sound (s := startText) binary_wf start_part (Nat.le_refl _) (Nat.zero_le _) (by omega)
        (by rw [Nat.sub_zero]; exact h.2.2)

end Bsrl
