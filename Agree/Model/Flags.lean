module

public import Kraken.X64.OmniSemantics
public import X86.Arith.Scalar

/-!
# The two models compute the same flags

Kraken defines the carry, auxiliary carry and overflow flags by comparing a result with the exact
sum or difference of integers. Rattle's model defines them by formulas on bits. These lemmas say that
the two definitions are equal at every width.
-/

@[expose] public section
namespace Agree
open X86.Insn
open Kraken.X64 (StatusFlags)

variable {n : Nat}

/-- The flags of Rattle's model that Kraken's model holds, with the same direction flag. -/
def flagsOf (s : StatusFlags) (df : Bool) : X86.Flags := ⟨s.cf, s.pf, s.af, s.zf, s.sf, s.of, df⟩

/-! ## The parity, zero and sign flags -/

theorem parity8 : ∀ y : BitVec 8, (y.cpop % 2 == 0#8) =
    (((List.range 8).filter (X86.Bits.bit y)).length % 2 == 0) := by decide +kernel

theorem parity (x : BitVec n) : ((x.take 8).cpop % 2 == BitVec.zero 8) =
    (((List.range 8).filter (X86.Bits.bit x)).length % 2 == 0) := by
  rw [show BitVec.zero 8 = 0#8 from rfl, parity8]
  have same : (List.range 8).filter (X86.Bits.bit (x.take 8)) =
      (List.range 8).filter (X86.Bits.bit x) := by
    refine List.filter_congr fun i h => ?_
    simp [X86.Bits.bit, BitVec.take, List.mem_range.1 h]
  rw [same]

/-- `from_result` is `resultFlags` with the three other flags given. -/
theorem from_result (x : BitVec n) (r : StatusFlags.from_result.Remaining) (f : X86.Flags) :
    flagsOf (.from_result x r) f.df =
      { resultFlags x f with cf := r.cf, af := r.af, of := r.of } := by
  simp only [flagsOf, StatusFlags.from_result, resultFlags, parity, X86.Bits.msb, X86.Bits.bit,
    BitVec.msb_eq_getLsbD_last]
  rfl

/-! ## Carries -/

theorem carry_add (x y : BitVec n) (c : Bool) (i : Nat) (h : i < n) :
    (x + y + X86.Bits.ofBool n c).getLsbD i =
      ((x.getLsbD i ^^ y.getLsbD i) ^^ BitVec.carry i x y c) := by
  have e : x + y + X86.Bits.ofBool n c = (BitVec.adc x y c).2 := by
    rw [BitVec.adc_spec]
    show _ = x + y + BitVec.setWidth n (BitVec.ofBool c)
    congr 1
    refine BitVec.eq_of_toNat_eq ?_
    cases c <;> simp [X86.Bits.ofBool, X86.Bits.ofNat]
  rw [e, BitVec.adc_spec, BitVec.getLsbD_add_add_bool h, Bool.xor_assoc]

/-- What a sum with a carry in says about one bit, in the form that both flag formulas use. -/
theorem carry_next {x y z : BitVec n} {c : Bool} (sum : z = x + y + X86.Bits.ofBool n c) {i : Nat}
    (h : i < n) : (x.getLsbD i && y.getLsbD i || (x.getLsbD i || y.getLsbD i) && !z.getLsbD i) =
      BitVec.carry (i + 1) x y c := by
  rw [BitVec.carry_succ, sum, carry_add x y c i h]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y c <;> rfl

theorem carry_in {x y z : BitVec n} {c : Bool} (sum : z = x + y + X86.Bits.ofBool n c) {i : Nat}
    (h : i < n) : (x.getLsbD i ^^ y.getLsbD i ^^ z.getLsbD i) = BitVec.carry i x y c := by
  rw [sum, carry_add x y c i h]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y c <;> rfl

theorem toNat_sum {x y z : BitVec n} {c : Bool} (sum : z = x + y + X86.Bits.ofBool n c) :
    z.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ n := by
  subst sum
  cases c <;> simp [X86.Bits.ofBool, X86.Bits.ofNat, BitVec.toNat_add]

/-- The carry out of the low `k` bits, as Kraken states it of an addition. -/
theorem carry_ne_add {x y z : BitVec n} {c : Bool} (sum : z = x + y + X86.Bits.ofBool n c) {k : Nat}
    (h : k ≤ n) : BitVec.carry k x y c =
      (((z.toNat % 2 ^ k : Nat) : Int) !=
        ((x.toNat % 2 ^ k : Nat) : Int) + ((y.toNat % 2 ^ k : Nat) : Int) + ((c.toNat : Nat) : Int)) := by
  have pos := Nat.two_pow_pos k
  have low : z.toNat % 2 ^ k = (x.toNat % 2 ^ k + y.toNat % 2 ^ k + c.toNat) % 2 ^ k := by
    rw [toNat_sum sum, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
    simp [Nat.add_mod]
  have hx := Nat.mod_lt x.toNat pos
  have hy := Nat.mod_lt y.toNat pos
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  rw [low, Bool.eq_iff_iff, BitVec.carry, decide_eq_true_iff, bne_iff_ne]
  generalize x.toNat % 2 ^ k = a at *
  generalize y.toNat % 2 ^ k = b at *
  by_cases big : 2 ^ k ≤ a + b + c.toNat
  · rw [Nat.mod_eq_sub_mod big, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The same carry, as Kraken states it of the subtraction `x = z - y - c`. -/
theorem carry_ne_sub {x y z : BitVec n} {c : Bool} (sum : z = x + y + X86.Bits.ofBool n c) {k : Nat}
    (h : k ≤ n) : BitVec.carry k x y c =
      (((x.toNat % 2 ^ k : Nat) : Int) !=
        ((z.toNat % 2 ^ k : Nat) : Int) - ((y.toNat % 2 ^ k : Nat) : Int) - ((c.toNat : Nat) : Int)) := by
  rw [carry_ne_add sum h, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  omega

theorem toInt_msb (x : BitVec n) :
    x.toInt = (x.toNat : Int) - (if x.msb then (2 ^ n : Nat) else 0 : Nat) := by
  rw [BitVec.toInt_eq_msb_cond]
  split <;> simp_all

/-- The sum overflows exactly if the operands have one sign and the result the other. -/
theorem overflow {x y z : BitVec n} {c : Bool} (sum : z = x + y + X86.Bits.ofBool n c)
    (pos : 0 < n) : ((x.msb ^^ z.msb) && (y.msb ^^ z.msb)) =
      (z.toInt != x.toInt + y.toInt + ((c.toNat : Nat) : Int)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have two : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  have hx := x.isLt
  have hy := y.isLt
  have hz := toNat_sum sum
  have carried : z.toNat = x.toNat + y.toNat + c.toNat ∨
      z.toNat + 2 ^ (m + 1) = x.toNat + y.toNat + c.toNat := by
    by_cases big : 2 ^ (m + 1) ≤ x.toNat + y.toNat + c.toNat
    · rw [Nat.mod_eq_sub_mod big, Nat.mod_eq_of_lt (by omega)] at hz
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hz
      omega
  have hz' := z.isLt
  have mx := BitVec.msb_eq_decide x
  have my := BitVec.msb_eq_decide y
  have mz := BitVec.msb_eq_decide z
  simp only [Nat.add_sub_cancel] at mx my mz
  rw [Bool.eq_iff_iff, bne_iff_ne, toInt_msb x, toInt_msb y, toInt_msb z, mx, my, mz]
  rw [two] at hx hy hz' carried ⊢
  clear hz mx my mz sum two
  generalize x.toNat = a at *
  generalize y.toNat = b at *
  generalize z.toNat = d at *
  generalize 2 ^ m = M at *
  by_cases ax : M ≤ a <;> by_cases ay : M ≤ b <;> by_cases az : M ≤ d <;>
    simp [ax, ay, az] <;> omega

/-! ## Addition and subtraction -/

theorem take_unsigned (x : BitVec n) (k : Nat) :
    (x.take k).unsigned = ((x.toNat % 2 ^ k : Nat) : Int) := by
  simp [BitVec.unsigned, BitVec.take]

theorem unsigned_mod (x : BitVec n) : x.unsigned = ((x.toNat % 2 ^ n : Nat) : Int) := by
  rw [Nat.mod_eq_of_lt x.isLt]
  rfl

/-- Kraken's flags of `z = x + y + c`, with `x` and `y` in either order. -/
theorem add_flags {x y z : BitVec n} {c : Bool} (sum : z = x + y + X86.Bits.ofBool n c)
    (wide : 5 ≤ n) (f : X86.Flags) :
    flagsOf (.from_result z {
      cf := z.unsigned != x.unsigned + y.unsigned + ((c.toNat : Nat) : Int)
      af := (z.take 4).unsigned != (x.take 4).unsigned + (y.take 4).unsigned + ((c.toNat : Nat) : Int)
      of := z.signed != x.signed + y.signed + ((c.toNat : Nat) : Int) }) f.df = addFlags x y z f := by
  rw [from_result, addFlags]
  simp only [take_unsigned, unsigned_mod x, unsigned_mod y, unsigned_mod z,
    ← carry_ne_add sum (Nat.le_refl n), ← carry_ne_add sum (k := 4) (by omega), BitVec.signed,
    ← overflow sum (by omega), ← carry_in sum (i := 4) (by omega)]
  have last := carry_next sum (i := n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at last
  rw [← last]
  simp [X86.Bits.msb, X86.Bits.bit, BitVec.msb_eq_getLsbD_last, show n - 1 < n by omega,
    show 4 < n by omega]

/-- Kraken's flags of `x = z - y - c`. -/
theorem sub_flags {x y z : BitVec n} {c : Bool} (sum : z = x + y + X86.Bits.ofBool n c)
    (wide : 5 ≤ n) (f : X86.Flags) :
    flagsOf (.from_result x {
      cf := x.unsigned != z.unsigned - y.unsigned - ((c.toNat : Nat) : Int)
      af := (x.take 4).unsigned != (z.take 4).unsigned - (y.take 4).unsigned - ((c.toNat : Nat) : Int)
      of := x.signed != z.signed - y.signed - ((c.toNat : Nat) : Int) }) f.df = subFlags z y x f := by
  have over : (x.signed != z.signed - y.signed - ((c.toNat : Nat) : Int)) =
      ((x.msb ^^ z.msb) && (y.msb ^^ z.msb)) := by
    rw [overflow sum (by omega), Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    unfold BitVec.signed
    omega
  rw [from_result, subFlags]
  simp only [take_unsigned, unsigned_mod x, unsigned_mod y, unsigned_mod z, over,
    ← carry_ne_sub sum (Nat.le_refl n), ← carry_ne_sub sum (k := 4) (by omega),
    ← carry_in sum (i := 4) (by omega)]
  have last := carry_next sum (i := n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at last
  rw [← last]
  simp only [X86.Bits.msb, X86.Bits.bit, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, show n - 1 < n by omega, decide_true,
    Bool.true_and]
  cases x.getLsbD (n - 1) <;> cases y.getLsbD (n - 1) <;> cases z.getLsbD (n - 1) <;>
    cases x.getLsbD 4 <;> cases y.getLsbD 4 <;> cases z.getLsbD 4 <;> rfl

/-! ## The flags of each instruction, as Kraken's model writes them -/

theorem addFlags_comm (a b x : BitVec n) (f : X86.Flags) : addFlags a b x f = addFlags b a x f := by
  unfold addFlags
  rw [BitVec.and_comm a b, BitVec.or_comm a b, BitVec.xor_comm a b, BitVec.and_comm (a ^^^ x)]

theorem ofBool_false : X86.Bits.ofBool n false = 0#n := rfl

theorem ofBool_eq (c : Bool) : X86.Bits.ofBool n c = BitVec.ofNat n c.toNat := by cases c <;> rfl

theorem flags_adc (wide : 5 ≤ n) (a b : BitVec n) (c : Bool) (f : X86.Flags) :
    addFlags b a (b + a + X86.Bits.ofBool n c) f =
    flagsOf (.from_result (a + b + BitVec.ofNat n c.toNat) {
      cf := (a + b + BitVec.ofNat n c.toNat).unsigned != a.unsigned + b.unsigned + (c.toNat : Int)
      af := ((a + b + BitVec.ofNat n c.toNat).take 4).unsigned !=
        (a.take 4).unsigned + (b.take 4).unsigned + (c.toNat : Int)
      of := (a + b + BitVec.ofNat n c.toNat).signed != a.signed + b.signed + (c.toNat : Int) })
      f.df := by
  rw [addFlags_comm, BitVec.add_comm b a, ofBool_eq]
  exact (add_flags (by rw [ofBool_eq]) wide f).symm

theorem flags_add (wide : 5 ≤ n) (a b : BitVec n) (f : X86.Flags) :
    addFlags b a (b + a) f = flagsOf (.from_result (a + b) {
      cf := (a + b).unsigned != a.unsigned + b.unsigned
      af := ((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned
      of := (a + b).signed != a.signed + b.signed }) f.df := by
  have := flags_adc wide a b false f
  simpa [ofBool_false] using this

theorem difference (a b : BitVec n) (c : Bool) :
    a = (a - b - BitVec.ofNat n c.toNat) + b + X86.Bits.ofBool n c := by
  rw [ofBool_eq]
  generalize BitVec.ofNat n c.toNat = d
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
    show -b + (-d + (b + d)) = 0#n by
      rw [← BitVec.add_assoc (-d), BitVec.add_comm (-d) b, BitVec.add_assoc b, BitVec.add_left_neg,
        BitVec.add_zero, BitVec.add_left_neg], BitVec.add_zero]

theorem flags_sbb (wide : 5 ≤ n) (a b : BitVec n) (c : Bool) (f : X86.Flags) :
    subFlags a b (a - b - X86.Bits.ofBool n c) f =
    flagsOf (.from_result (a - b - BitVec.ofNat n c.toNat) {
      cf := (a - b - BitVec.ofNat n c.toNat).unsigned != a.unsigned - b.unsigned - (c.toNat : Int)
      af := ((a - b - BitVec.ofNat n c.toNat).take 4).unsigned !=
        (a.take 4).unsigned - (b.take 4).unsigned - (c.toNat : Int)
      of := (a - b - BitVec.ofNat n c.toNat).signed != a.signed - b.signed - (c.toNat : Int) })
      f.df := by
  rw [ofBool_eq]
  exact (sub_flags (difference a b c) wide f).symm

theorem flags_sub (wide : 5 ≤ n) (a b : BitVec n) (f : X86.Flags) :
    subFlags a b (a - b) f = flagsOf (.from_result (a - b) {
      cf := (a - b).unsigned != a.unsigned - b.unsigned
      af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
      of := (a - b).signed != a.signed - b.signed }) f.df := by
  have := flags_sbb wide a b false f
  simpa [ofBool_false] using this

theorem one_facts (wide : 5 ≤ n) : (1#n).unsigned = 1 ∧ ((1#n).take 4).unsigned = 1 ∧
    (1#n).signed = 1 := by
  have big : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) wide
  have one : (1#n).toNat = 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [BitVec.unsigned, one]; rfl, by rw [take_unsigned, one]; rfl, ?_⟩
  rw [BitVec.signed, BitVec.toInt_eq_toNat_cond, one, ite_eq_left (by omega)]
  rfl

theorem flags_inc (wide : 5 ≤ n) (a : BitVec n) (f : X86.Flags) :
    { addFlags a 1#n (a + 1#n) f with cf := f.cf } = flagsOf (.from_result (a + 1#n) {
      cf := f.cf
      af := ((a + 1#n).take 4).unsigned != (a.take 4).unsigned + 1
      of := (a + 1#n).signed != a.signed + 1 }) f.df := by
  have ⟨_, low, signed⟩ := one_facts wide
  have := flags_add wide 1#n a f
  rw [BitVec.add_comm 1#n a, low, signed, Int.add_comm 1, Int.add_comm 1] at this
  rw [this]
  rfl

theorem flags_dec (wide : 5 ≤ n) (a : BitVec n) (f : X86.Flags) :
    { subFlags a 1#n (a - 1#n) f with cf := f.cf } = flagsOf (.from_result (a - 1#n) {
      cf := f.cf
      af := ((a - 1#n).take 4).unsigned != (a.take 4).unsigned - 1
      of := (a - 1#n).signed != a.signed - 1 }) f.df := by
  have ⟨_, low, signed⟩ := one_facts wide
  have := flags_sub wide a 1#n f
  rw [low, signed] at this
  rw [this]
  rfl

theorem flags_neg (wide : 5 ≤ n) (b : BitVec n) (f : X86.Flags) :
    subFlags 0#n b (-b) f = flagsOf (.from_result (-b) {
      cf := b != 0
      af := b.take 4 != 0
      of := (-b).signed != -b.signed }) f.df := by
  have h := flags_sub wide 0#n b f
  rw [BitVec.zero_sub] at h
  rw [h]
  have nat : (-b).toNat = (2 ^ n - b.toNat) % 2 ^ n := BitVec.toNat_neg ..
  have lt := b.isLt
  have big : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) wide
  have dvd : 2 ^ n = 16 * 2 ^ (n - 4) := by
    rw [show 16 = 2 ^ 4 by rfl, ← Nat.pow_add]; congr 1; omega
  congr 3
  · rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    simp only [BitVec.unsigned, nat, Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
    by_cases z : b.toNat = 0
    · simp [z]
    · rw [Nat.mod_eq_of_lt (by omega)]
      have : (0#n).toNat = 0 := by simp
      have : BitVec.toNat (0 : BitVec n) = 0 := by simp
      omega
  · have zero : b.take 4 = 0 ↔ b.toNat % 16 = 0 := by
      rw [← BitVec.toNat_inj]
      simp [BitVec.take]
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, take_unsigned, take_unsigned, take_unsigned, nat,
      Ne, Ne, zero, dvd, BitVec.toNat_ofNat, Nat.zero_mod]
    rw [dvd] at lt
    by_cases z : b.toNat = 0
    · simp [z]
    · rw [Nat.mod_eq_of_lt (a := _ - _) (by omega)]
      omega
  · simp [BitVec.signed]

theorem flags_logic (x : BitVec n) (af : Bool) (f : X86.Flags) :
    { resultFlags x f with cf := false, of := false, af := af } =
      flagsOf (.from_result x { cf := false, of := false, af }) f.df :=
  (from_result x { cf := false, of := false, af } f).symm

/-! ## Names for some of them -/

def statusAdc (a b : BitVec n) (c : Bool) : StatusFlags :=
  .from_result (a + b + BitVec.ofNat n c.toNat) {
      cf := (a + b + BitVec.ofNat n c.toNat).unsigned != a.unsigned + b.unsigned + (c.toNat : Int)
      af := ((a + b + BitVec.ofNat n c.toNat).take 4).unsigned !=
        (a.take 4).unsigned + (b.take 4).unsigned + (c.toNat : Int)
      of := (a + b + BitVec.ofNat n c.toNat).signed != a.signed + b.signed + (c.toNat : Int) }

def statusSbb (a b : BitVec n) (c : Bool) : StatusFlags :=
  .from_result (a - b - BitVec.ofNat n c.toNat) {
      cf := (a - b - BitVec.ofNat n c.toNat).unsigned != a.unsigned - b.unsigned - (c.toNat : Int)
      af := ((a - b - BitVec.ofNat n c.toNat).take 4).unsigned !=
        (a.take 4).unsigned - (b.take 4).unsigned - (c.toNat : Int)
      of := (a - b - BitVec.ofNat n c.toNat).signed != a.signed - b.signed - (c.toNat : Int) }

def statusSub (a b : BitVec n) : StatusFlags :=
  .from_result (a - b) {
      cf := (a - b).unsigned != a.unsigned - b.unsigned
      af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
      of := (a - b).signed != a.signed - b.signed }

def statusInc (a : BitVec n) (c : Bool) : StatusFlags :=
  .from_result (a + 1#n) {
      cf := c
      af := ((a + 1#n).take 4).unsigned != (a.take 4).unsigned + 1
      of := (a + 1#n).signed != a.signed + 1 }

def statusDec (a : BitVec n) (c : Bool) : StatusFlags :=
  .from_result (a - 1#n) {
      cf := c
      af := ((a - 1#n).take 4).unsigned != (a.take 4).unsigned - 1
      of := (a - 1#n).signed != a.signed - 1 }

def statusNeg (b : BitVec n) : StatusFlags :=
  .from_result (-b) {
      cf := b != 0
      af := b.take 4 != 0
      of := (-b).signed != -b.signed }

theorem flags_statusInc (wide : 5 ≤ n) (a : BitVec n) {f : X86.Flags} {c : Bool} (e : f.cf = c) :
    { addFlags a 1#n (a + 1#n) f with cf := f.cf } = flagsOf (statusInc a c) f.df :=
  e ▸ flags_inc wide a f

theorem flags_statusDec (wide : 5 ≤ n) (a : BitVec n) {f : X86.Flags} {c : Bool} (e : f.cf = c) :
    { subFlags a 1#n (a - 1#n) f with cf := f.cf } = flagsOf (statusDec a c) f.df :=
  e ▸ flags_dec wide a f

end Agree
