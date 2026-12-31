module

public import Agree.Model.Rel
import all Kraken.Mem

/-!
# Loads and stores of the two models

If Kraken's model allows a load or a store, Rattle's model carries it out with the same result, for
any alignment and across pages.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem
open Kraken.X64 (Width MachineData Effects)

variable {W : BitVec 64 → Prop} {post : Kraken.MachineState MachineData → Prop}
  {k : MachineData} {w : Width} {addr : BitVec 64}

/-! ## Kraken's side -/

/-- `v` is the value of the bytes from `addr` on. -/
def Value (d : DataMem) (addr : BitVec 64) (w : Width) (v : BitVec w.bits) : Prop :=
  ∀ i, i < w.bytes → ∃ b : UInt8, d[addr + BitVec.ofNat 64 i]? = some b ∧
    b.toBitVec = Bits.lane v 8 i

/-- A value in memory is unique. -/
theorem Value.unique {w : Width} {d : DataMem} {a : BitVec 64} {u v : BitVec w.bits}
    (h : Value d a w u) (h' : Value d a w v) : u = v := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  have small : i / 8 < w.bytes := by cases w <;> simp only [Width.bits, Width.bytes] at lt ⊢ <;> omega
  obtain ⟨b, e, l⟩ := h (i / 8) small
  obtain ⟨b', e', l'⟩ := h' (i / 8) small
  rw [e] at e'
  cases e'
  have same := congrArg (·.getLsbD (i % 8)) (l.symm.trans l')
  simp only [getLsbD_lane _ _ _ (Nat.mod_lt i (by decide))] at same
  rwa [show 8 * (i / 8) + i % 8 = i by omega] at same

theorem mapM_id {α : Type} {xs : List (Option α)} {ys : List α} (h : xs.mapM id = some ys) :
    xs = ys.map some := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    simp only [id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, rfl, ys, h, rfl⟩ := h
    rw [ih h, List.map_cons]

theorem loadBytes_some {d : DataMem} {n : Nat} {bs : List UInt8}
    (h : Mem.loadBytes d addr n = some bs) : bs.length = n ∧
      ∀ i, i < n → d[addr + BitVec.ofNat 64 i]? = bs[i]? := by
  have e := mapM_id h
  have length : bs.length = n := by simpa using (congrArg List.length e).symm
  refine ⟨length, fun i l => ?_⟩
  have := congrArg (·[i]?) e
  simp only [List.getElem?_map, List.getElem?_range l, Option.map_some] at this
  rw [List.getElem?_eq_getElem (by omega)] at this ⊢
  simpa using this

/-- Byte `i` of a number made of bytes. -/
theorem byte_ofBytes : ∀ (bs : List UInt8) (i : Nat) (h : i < bs.length) (n : Nat),
    n = 8 * bs.length → Bits.lane (BitVec.ofInt n (Int.ofBytes bs)) 8 i = bs[i].toBitVec := by
  intro bs i h n e
  subst e
  have value : ∀ bs : List UInt8, Int.ofBytes bs = ((bs.foldr (fun b v => b.toNat + 256 * v) 0 : Nat) : Int) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [Int.ofBytes_cons, ih, List.foldr_cons]
      omega
  have digit : ∀ (bs : List UInt8) (i : Nat) (h : i < bs.length),
      (bs.foldr (fun b v => b.toNat + 256 * v) 0) / 2 ^ (8 * i) % 256 = bs[i].toNat := by
    intro bs
    induction bs with
    | nil => nofun
    | cons b bs ih =>
      intro i h
      have small := b.toNat_lt
      cases i with
      | zero =>
        simp only [List.foldr_cons, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
        omega
      | succ i =>
        rw [show 2 ^ (8 * (i + 1)) = 256 * 2 ^ (8 * i) by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm],
          ← Nat.div_div_eq_div_mul, List.getElem_cons_succ, ← ih i (by simpa using h), List.foldr_cons]
        congr 2
        omega
  have bound : bs.foldr (fun b v => b.toNat + 256 * v) 0 < 2 ^ (8 * bs.length) := by
    clear h
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have small := b.toNat_lt
      rw [List.length_cons, Nat.mul_succ, Nat.pow_add, List.foldr_cons]
      omega
  refine BitVec.eq_of_toNat_eq ?_
  rw [← Bits.toNat, Bits.toNat_lane, value, BitVec.ofInt_natCast, Bits.toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound,
    digit bs i h]
  rfl

theorem bits_bytes (w : Width) : w.bits = 8 * w.bytes := by cases w <;> rfl

theorem value_of_load {d : DataMem} {i : Int} (h : Mem.loadInt d addr w.bytes = some i) :
    Value d addr w (BitVec.ofInt w.bits i) := by
  rw [Mem.loadInt, Option.map_eq_some_iff] at h
  obtain ⟨bs, h, rfl⟩ := h
  have ⟨length, bytes⟩ := loadBytes_some h
  intro i l
  refine ⟨bs[i]'(by omega), ?_, (byte_ofBytes bs i (by omega) _ (by rw [bits_bytes, length])).symm⟩
  rw [bytes i l, List.getElem?_eq_getElem]

theorem Allows.load {ret : w.type → MachineData → Effects} (h : Allows W post (k.load addr w ret)) :
    ∃ v, Value k.dmem addr w v ∧ Allows W post (ret v k) := by
  unfold MachineData.load Kraken.require_access at h
  have : Allows W post (match Mem.loadInt k.dmem addr w.bytes with
    | .some i => ret (.ofInt _ i) k
    | .none => .nonmem_load k.dmem addr w.bits (fun v dmem => ret v { k with dmem })) := by
    dsimp only at h
    split at h <;> exact h
  split at this
  · rename_i i e
    exact ⟨_, value_of_load e, this⟩
  · exact this.elim

theorem Allows.store {v : w.type} {ret : MachineData → Effects}
    (h : Allows W post (k.store addr v ret)) :
    (∃ v', Value k.dmem addr w v') ∧
      (addr.toNat + w.bytes ≤ 2 ^ 64 → ∀ x : BitVec 64, addr.toNat ≤ x.toNat →
        x.toNat < addr.toNat + w.bytes → W x) ∧
      Allows W post (ret { k with dmem := Mem.storeInt k.dmem addr w.bytes v.toInt }) := by
  unfold MachineData.store Kraken.require_access at h
  have bytes : (UInt64.ofNat w.bytes).toNat = w.bytes := by cases w <;> rfl
  have start : (addr.toFin.castSucc).val = addr.toNat := rfl
  have : (addr.toNat + w.bytes ≤ 2 ^ 64 → ∀ x : BitVec 64, addr.toNat ≤ x.toNat →
        x.toNat < addr.toNat + w.bytes → W x) ∧
      Allows W post (match Mem.loadInt k.dmem addr w.bytes with
        | .some _ => ret { k with dmem := Mem.storeInt k.dmem addr w.bytes v.toInt }
        | .none => .nonmem_store k.dmem addr v (fun dmem' => ret { k with dmem := dmem' })) := by
    dsimp only at h
    split at h
    · refine ⟨fun _ x l u => h.1 x l ?_, h.2⟩
      dsimp only
      rw [bytes, start]
      exact u
    · rename_i big
      rw [bytes, start] at big
      exact ⟨fun small => (big small).elim, h.2.2⟩
  obtain ⟨own, this⟩ := this
  split at this
  · rename_i i e
    exact ⟨⟨_, value_of_load e⟩, own, this⟩
  · exact this.elim

theorem Value.stored {d : DataMem} {v : w.type} :
    Value (Mem.storeInt d addr w.bytes v.toInt) addr w v := by
  intro i l
  have length := Int.toBytes_length w.bytes v.toInt
  have le : w.bytes ≤ 8 := by cases w <;> decide
  refine ⟨(Int.toBytes w.bytes v.toInt)[i]'(by omega), ?_, ?_⟩
  · rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    have := get?_At_idx (Int.toBytes w.bytes v.toInt) addr i (by omega) (by omega)
    rw [Std.ExtHashMap.get?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [this, Option.some_or]
  · rw [← byte_ofBytes _ i _ w.bits (by rw [length, bits_bytes]),
      BitVec.ofInt_ofBytes_toBytes _ _ (bits_bytes w)]

theorem stored_outside {d : DataMem} {v : w.type} {x : BitVec 64}
    (h : ∀ i, i < w.bytes → x ≠ addr + BitVec.ofNat 64 i) :
    (Mem.storeInt d addr w.bytes v.toInt)[x]? = d[x]? := by
  rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have : ((Int.toBytes w.bytes v.toInt).At addr)[x]? = none := by
    refine Std.ExtHashMap.getElem?_eq_none fun held => ?_
    obtain ⟨i, l, e⟩ := (mem_At_iff _ _ _).1 held
    rw [Int.toBytes_length] at l
    exact h i l e
  rw [this, Option.none_or]

/-! ## Rattle's side -/

/-- What holds of the process around an instruction. No byte has two addresses. A page fault on memory
of the process starts the instruction again; the flags that the fault leaves behind satisfy `late`. -/
structure Setting (s : WpEnv) (late : Flags → Prop) (x : InstrState) : Prop where
  apart : s.space.Apart
  plain : Plain x.saved.user
  calm : NothingPending x.saved.hidden
  unchanged : late x.saved.flags
  restarts : ∀ f la acc cause, late f → (s.space.lookup acc.kind la.toNat).isSome →
    s.onFault (.pageFault la acc cause) ⟨{ x.saved with flags := f }, x.mem, true⟩

variable {late : Flags → Prop} {x y : InstrState}

theorem Setting.same {s : WpEnv} (t : Setting s late x) (saved : y.saved = x.saved)
    (mem : y.mem = x.mem) : Setting s late y :=
  ⟨t.apart, saved ▸ t.plain, saved ▸ t.calm, saved ▸ t.unchanged, saved ▸ mem ▸ t.restarts⟩

theorem Setting.again {s : WpEnv} (t : Setting s late x) : s.Restarts x :=
  fun la acc cause => t.restarts _ la acc cause t.unchanged

theorem lane_word {v : w.type} {i : Nat} : Bits.lane (word v) 8 i = Bits.lane v 8 i := by
  cases w <;> rfl

theorem bytes_size (w : Width) : (size w).bytes = w.bytes := by cases w <;> rfl

theorem bits_size (w : Width) : (size w).bits = w.bits := by cases w <;> rfl

theorem bytes_small (w : Width) : 0 < w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide

variable {s : WpEnv} {m m' : Contents} {v : w.type} {d : DataMem} {loc : Loc}

theorem mem_of_some {x : BitVec 64} {b : UInt8} (h : d[x]? = some b) : x ∈ d :=
  Std.ExtHashMap.mem_iff_isSome_getElem?.2 (by rw [h]; rfl)

theorem MemRel.low_range (rel : MemRel s W d m) (here : Value d addr w v) :
    addr.toNat + w.bytes ≤ 2 ^ 47 ∧
      ∀ i, i < w.bytes → (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
  have ⟨pos, small⟩ := bytes_small w
  have at' i (h : i < w.bytes) : (addr + BitVec.ofNat 64 i).toNat < 2 ^ 47 :=
    have ⟨_, held, _⟩ := here i h
    rel.low _ (mem_of_some held)
  have first := at' 0 pos
  have last := at' (w.bytes - 1) (by omega)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at first last ⊢
  exact ⟨by omega, fun i h => by omega⟩

theorem MemRel.usable_read (rel : MemRel s W d m) (here : Value d addr w v) :
    Usable s.space .read addr.toNat (size w).bytes := by
  have ⟨low, sum⟩ := rel.low_range here
  rw [bytes_size]
  refine ⟨low, fun i h => ?_⟩
  have ⟨_, held, _⟩ := here i h
  have ⟨_, found, _⟩ := rel.read _ _ held
  rw [← sum i h, found]
  rfl

theorem MemRel.usable_write (rel : MemRel s W d m) (here : Value d addr w v)
    (own : ∀ i, i < w.bytes → W (addr + BitVec.ofNat 64 i)) :
    Usable s.space .write addr.toNat (size w).bytes := by
  have ⟨low, sum⟩ := rel.low_range here
  rw [bytes_size]
  refine ⟨low, fun i h => ?_⟩
  have ⟨_, held, _⟩ := here i h
  have ⟨_, _, found, _⟩ := rel.write _ (mem_of_some held) (own i h)
  rw [← sum i h, found]
  rfl

theorem Located.get {kind : AccessKind} {la n : Nat} (l : Located s.space kind la n loc) {i : Nat}
    (h : i < n) : loc[i]? = s.space.lookup kind (la + i) := by
  have e := congrArg (·[i]?) l
  have := l.length
  simp only [List.getElem?_map, List.getElem?_range' h, Option.map_some] at e
  rw [List.getElem?_eq_getElem (by omega)] at e ⊢
  simpa using e

theorem Located.nodup {kind : AccessKind} {la n : Nat} (apart : s.space.Apart)
    (l : Located s.space kind la n loc) : loc.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj lt same
  have length := l.length
  have at' := l.get (i := i) (by omega)
  have at'' := l.get (i := j) (by omega)
  rw [List.getElem?_eq_getElem hi] at at'
  rw [List.getElem?_eq_getElem hj, ← same] at at''
  have := apart _ _ _ _ _ at'.symm at''.symm
  omega

/-- The bytes found by a load hold the value that Kraken's model loads. -/
theorem MemRel.loads (rel : MemRel s W d m) (here : Value d addr w v)
    (l : ∀ i, i < w.bytes → loc[i]? = s.space.lookup .read (addr.toNat + i))
    (length : loc.length = w.bytes) :
    s.space.Permits .read loc ∧ (∀ a ∈ loc, s.footprint.stable a) ∧
      m.read (size w).bits loc = word v := by
  have ⟨low, sum⟩ := rel.low_range here
  have each i (h : i < w.bytes) : ∃ a, loc[i]? = some a ∧ s.footprint.stable a ∧
      s.space.lookup .read (addr.toNat + i) = some a ∧ m.get a = Bits.lane (word v) 8 i := by
    have ⟨b, held, value⟩ := here i h
    have ⟨a, found, stable, byte⟩ := rel.read _ _ held
    rw [sum i h] at found
    exact ⟨a, (l i h).trans found, stable, found, by rw [byte, value, lane_word]⟩
  refine ⟨fun a inside => ?_, fun a inside => ?_, ?_⟩
  · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    have ⟨a, e, _, found, _⟩ := each i (by omega)
    rw [List.getElem?_eq_getElem h] at e
    exact ⟨_, e ▸ found⟩
  · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    have ⟨a, e, stable, _⟩ := each i (by omega)
    rw [List.getElem?_eq_getElem h] at e
    exact (Option.some.inj e) ▸ stable
  · refine ((Contents.holds_place (by rw [bits_size, length, bits_bytes])).1
      (Contents.holds_iff.2 (List.forall_mem_map.2 ?_))).symm
    rintro ⟨a, i⟩ inside
    have at' := List.mk_mem_zipIdx_iff_getElem?.1 inside
    have ⟨h, _⟩ := List.getElem?_eq_some_iff.1 at'
    have ⟨a', e, _, _, value⟩ := each i (by omega)
    obtain rfl := Option.some.inj (at'.symm.trans e)
    exact value

theorem MemRel.owned (rel : MemRel s W d m) (here : Value d addr w v)
    (own : ∀ i, i < w.bytes → W (addr + BitVec.ofNat 64 i))
    (l : Located s.space .write addr.toNat (size w).bytes loc) :
    (∀ i, i < w.bytes → loc[i]? = s.space.lookup .read (addr.toNat + i)) ∧
      s.space.Permits .write loc ∧ s.footprint.Writes loc := by
  have ⟨low, sum⟩ := rel.low_range here
  have length := l.length
  rw [bytes_size] at l length
  have each i (h : i < w.bytes) : ∃ a, loc[i]? = some a ∧ s.space.lookup .read (addr.toNat + i) = some a ∧
      s.space.lookup .write (addr.toNat + i) = some a ∧ s.footprint.writable a := by
    have ⟨b, held, _⟩ := here i h
    have ⟨a, read, write, free⟩ := rel.write _ (mem_of_some held) (own i h)
    rw [sum i h] at read write
    exact ⟨a, (l.get h).trans write, read, write, free⟩
  refine ⟨fun i h => ?_, fun a inside => ?_, fun a inside => ?_⟩
  · have ⟨a, e, read, _⟩ := each i h
    rw [e, read]
  all_goals
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    have ⟨a, e, _, write, free⟩ := each i (by omega)
    rw [List.getElem?_eq_getElem h] at e
    obtain rfl := Option.some.inj e
  · exact ⟨_, write⟩
  · exact free

/-- After the same store, the memories agree again. -/
theorem MemRel.stores {v' : w.type} (apart : s.space.Apart) (rel : MemRel s W d m)
    (here : Value d addr w v')
    (l : ∀ i, i < w.bytes → loc[i]? = s.space.lookup .read (addr.toNat + i))
    (length : loc.length = w.bytes) (stored : Stored loc (word v) (fun _ => True) m m') :
    MemRel s W (Mem.storeInt d addr w.bytes v.toInt) m' := by
  have ⟨low, sum⟩ := rel.low_range here
  have before {x : BitVec 64} (h : x ∈ Mem.storeInt d addr w.bytes v.toInt) : x ∈ d := by
    by_cases hit : ∃ i, i < w.bytes ∧ x = addr + BitVec.ofNat 64 i
    · obtain ⟨i, lt, rfl⟩ := hit
      have ⟨_, held, _⟩ := here i lt
      exact mem_of_some held
    · have e := stored_outside (d := d) (v := v) (x := x) (addr := addr)
        fun i h e => hit ⟨i, h, e⟩
      rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at h ⊢
      rwa [e] at h
  refine ⟨fun x h => rel.low x (before h), fun x b h => ?_, fun x h => rel.write x (before h)⟩
  by_cases hit : ∃ i, i < w.bytes ∧ x = addr + BitVec.ofNat 64 i
  · obtain ⟨i, lt, rfl⟩ := hit
    have ⟨b', held, value⟩ := Value.stored (d := d) (addr := addr) (v := v) i lt
    obtain rfl := Option.some.inj (h.symm.trans held)
    have ⟨_, old, _⟩ := here i lt
    have ⟨a, found, stable, _⟩ := rel.read _ _ old
    refine ⟨a, found, stable, ?_⟩
    rw [sum i lt] at found
    rw [stored.there i a ((l i lt).trans found) trivial, lane_word, value]
  · rw [stored_outside fun i h e => hit ⟨i, h, e⟩] at h
    have ⟨a, found, stable, byte⟩ := rel.read _ _ h
    refine ⟨a, found, stable, (stored.outside a fun inside => hit ?_).trans byte⟩
    have ⟨i, e⟩ := List.mem_iff_getElem?.1 inside
    have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 e
    rw [l i (by omega)] at e
    have same := apart _ _ _ _ _ found e
    refine ⟨i, by omega, BitVec.eq_of_toNat_eq ?_⟩
    rw [same, sum i (by omega)]

end Agree
