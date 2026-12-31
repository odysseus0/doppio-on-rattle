module

public import Agree.Process.Madvise

/-!
# The buffer of a `read`

Doppio reads its input into pages that `mmap` gave it (`Buffered`). So the bytes that the kernel stores there change
neither the code nor anything else that the invariant speaks of, and Doppio's memory changes within the buffer only.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel ChangedIn Mapped HasAt)

/-- After the reply `a` to `read`, which stored `bytes`. The list of reads under way is internal to
the kernel. -/
def filled (v : View interface State) (i : Nat) (q : Request) (a : q.Reply) (la : Nat)
    (bytes : List Byte) (readings : List Reading) : View interface State :=
  { answered v i q a with
    kernel := { v.kernel with readings := readings }
    mem := v.kernel.space.store v.mem la bytes }

section
variable {f : Doppio.File} {p0 : Proc} {B : Base f p0} {input : Option Input}
  {v : View interface State} {d : DataMem} {a : BitVec 64} {n : Nat}

/-- **The buffer lies in pages that `mmap` gave the process**, and does not wrap. -/
structure Buffered (B : Base f p0) (v : View interface State) (a : BitVec 64) (n : Nat)
    (old : List Byte) : Prop where
  size : old.length = n
  flat : ∀ k < n, (a + BitVec.ofNat 64 k).toNat = a.toNat + k
  user : ∀ k < n, a.toNat + k < 2 ^ 47
  reads : PointsTo v.kernel.space (rights B.pages.space) v.mem .read a.toNat old
  room : PointsTo v.kernel.space (rights B.pages.space) v.mem .write a.toNat old
  page : ∀ k < n, ∃ m, v.kernel.pages.get ((a.toNat + k) / pageBytes) = some m ∧ IsNew B.frames m

theorem Linked.buffered (l : Linked B input v) (mapped : Mapped d a n)
    (held : ∀ x : BitVec 64, x ∈ d →
      x.toNat < 2 ^ 47 ∧ ∃ a, v.kernel.space.lookup .read x.toNat = some a)
    (own : Doppio.BlockIn (Doppio.Own p0) a n) : ∃ old, Buffered B v a n old := by
  have flat := no_wrap fun k small => (held _ (Mapped.byte mapped small)).1
  have user (k) (small : k < n) : a.toNat + k < 2 ^ 47 :=
    flat k small ▸ (held _ (Mapped.byte mapped small)).1
  have page (k) (small : k < n) : ∃ m, v.kernel.pages.get ((a.toNat + k) / pageBytes) = some m ∧
      IsNew B.frames m := by
    have ⟨_, _, found⟩ := held _ (Mapped.byte mapped small)
    have ⟨m, there, _, new, _⟩ := l.own found (own k small)
    exact ⟨m, flat k small ▸ there, new⟩
  let at_ := fun k => v.mem.get ((v.kernel.space.lookup .read (a.toNat + k)).getD 0)
  have points (kind : AccessKind) (data : kind = .read ∨ kind = .write) :
      PointsTo v.kernel.space (rights B.pages.space) v.mem kind a.toNat ((List.range n).map at_) := by
    refine ⟨fun k b found => ?_⟩
    obtain ⟨j, here, e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ found)
    obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.1 here
    rw [List.length_range] at small
    rw [List.getElem_range] at e
    have ⟨m, there, new⟩ := page k small
    have allowed (kind : AccessKind) (data : kind = .read ∨ kind = .write) :
        m.promised.allows kind = true := by rw [new.1]; rcases data with rfl | rfl <;> rfl
    have read := lookup_held there (allowed .read (.inl rfl))
    refine ⟨_, lookup_held there (allowed kind data), ?_, ?_⟩
    · rw [← e]
      simp only [at_, read, Option.getD_some]
    · rcases data with rfl | rfl
      · trivial
      · refine ⟨trivial, B.writable ?_⟩
        have := new.2
        unfold pageBytes
        omega
  exact ⟨_, by simp, flat, user, points _ (.inl rfl), points _ (.inr rfl), page⟩

/-- No page of the buffer is one that `MADV_FREE` gave up. -/
theorem Buffered.settled {old : List Byte} (b : Buffered B v a n old) :
    v.kernel.freedUnder ⟨a, n, .write⟩ = [] := by
  refine List.filter_eq_nil_iff.2 fun i member => ?_
  have ⟨low, high⟩ := List.mem_range'_1.1 member
  have inside : i ∈ (pagesUnder ⟨a, n, .write⟩).toList := List.mem_range'_1.2 ⟨low, by omega⟩
  have some_ : n ≠ 0 := by
    rintro rfl
    exact absurd (contains_iff.1 (mem_toList.1 inside)) (by simp [pagesUnder, nowhere])
  have e : pagesUnder ⟨a, n, .write⟩ = .around a n := ite_eq_right (by simpa using some_)
  rw [e] at inside
  have inside := contains_iff.1 (mem_toList.1 inside)
  have first : (PageRange.around a n).first = a.toNat / 4096 := rfl
  have count : (PageRange.around a n).count = (a.toNat % 4096 + n + 4096 - 1) / 4096 := rfl
  rw [first, count] at inside
  have ⟨m, there, new⟩ := b.page (i * 4096 - a.toNat) (by omega)
  have e : (a.toNat + (i * 4096 - a.toNat)) / pageBytes = i := by unfold pageBytes; omega
  rw [e] at there
  rw [MmState.lazyFree, there, new.1]
  simp

/-- A place that `read` may change. -/
theorem Buffered.stored {old bytes : List Byte} (b : Buffered B v a n old) (short : bytes.length ≤ n)
    {x : PAddr} (inside : x ∈ v.kernel.space.loc .write a.toNat bytes.length) :
    B.frames * pageBytes ≤ x ∧ ∃ k < bytes.length, v.kernel.space.lookup .write (a.toNat + k) = some x := by
  have ⟨k, small, found⟩ := AddressSpace.mem_loc inside
  have ⟨m, there, new⟩ := b.page k (by omega)
  have ⟨m', there', _, e⟩ := held_of found
  cases there.symm.trans there'
  have := new.2
  refine ⟨?_, k, small, found⟩
  unfold pageBytes at *
  omega

theorem store_other {space : AddressSpace} {m : Contents} {la : Nat} {bytes : List Byte} {x : PAddr}
    (out : x ∉ space.loc .write la bytes.length) : (space.store m la bytes).get x = m.get x := by
  rw [AddressSpace.store, Contents.get_write,
    written_outside fun inside => out (mem_of_zip inside)]

/-- **The invariant again**, given what the reply adds to the record. -/
theorem Linked.filled {old bytes : List Byte} (l : Linked B input v) (b : Buffered B v a n old)
    (short : bytes.length ≤ n) {q : Request} {r : q.Reply} {readings : List Reading}
    {input' : Option Input}
    (table : ∀ t, Table B.descriptors input t → Table B.descriptors input' t)
    (record : Recorded B.thread input' (Agree.answered v B.thread q r).trace) :
    Linked B input' (Agree.filled v B.thread q r a.toNat bytes readings) :=
  { l with
    table := l.table.imp fun t h => ⟨h.1, table t h.2⟩
    zeros := fun x high => (store_other fun inside => by
      have ⟨_, k, _, found⟩ := b.stored short inside
      exact absurd (l.reach found).1 (Nat.not_lt.2 high)).trans (l.zeros x high)
    record := record }

/-- **The memory again.** -/
theorem Buffered.mem {old bytes : List Byte} (b : Buffered B v a n old) (short : bytes.length ≤ n)
    (mapped : Mapped d a n) (apart : v.kernel.space.Apart) {W : BitVec 64 → Prop} {s s' : WpEnv}
    (rel : MemRel s W d v.mem) (space : s.space = v.kernel.space)
    (rights_ : s.footprint = rights B.pages.space) (space' : s'.space = v.kernel.space)
    (rights' : s'.footprint = rights B.pages.space) :
    ChangedIn d a n (Mem.storeBytes d a (bytes.map UInt8.ofBitVec)) ∧
      MemRel s' W (Mem.storeBytes d a (bytes.map UInt8.ofBitVec))
        (v.kernel.space.store v.mem a.toNat bytes) := by
  have length : (bytes.map UInt8.ofBitVec).length = bytes.length := List.length_map _
  have top := a.isLt
  have fits : (bytes.map UInt8.ofBitVec).length ≤ 2 ^ 64 := by
    rw [length]
    by_cases none : bytes.length = 0
    · omega
    · have := b.user (bytes.length - 1) (by omega)
      omega
  have back (x : BitVec 64) : x = a + BitVec.ofNat 64 (x - a).toNat := ConLecheX86.Start.eq_add_of_sub a x
  have outside (x : BitVec 64) (h : ¬ (x - a).toNat < bytes.length) :
      (Mem.storeBytes d a (bytes.map UInt8.ofBitVec))[x]? = d[x]? :=
    ConLecheX86.Start.getElem?_storeBytes_out fits (length ▸ h)
  have domain (x : BitVec 64) : x ∈ Mem.storeBytes d a (bytes.map UInt8.ofBitVec) ↔ x ∈ d := by
    by_cases h : (x - a).toNat < bytes.length
    · exact ⟨fun _ => mapped x (by omega), fun there => ConLecheX86.Start.mem_storeBytes there⟩
    · rw [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.mem_iff_isSome_getElem?, outside x h]
  refine ⟨⟨domain, fun x h => outside x (by omega)⟩, fun x h => rel.low x ((domain x).1 h), ?_, ?_⟩
  · intro x value held
    rw [space', rights']
    by_cases h : (x - a).toNat < bytes.length
    · have got := ConLecheX86.Start.getElem?_storeBytes_in (m := d) (a := a) fits
        (i := (x - a).toNat) (length ▸ h)
      rw [← back x, held, List.getElem_map] at got
      have new := (b.reads.store b.room apart (b.size ▸ short)).byte (x - a).toNat bytes[(x - a).toNat]
        (by rw [List.getElem?_append_left h, List.getElem?_eq_getElem h])
      rw [← b.flat _ (by omega), ← back x] at new
      have ⟨y, found, value, _⟩ := new
      exact ⟨y, found, trivial, value.trans (by rw [Option.some.inj got])⟩
    · have ⟨y, found, _, old⟩ := rel.read x value (outside x h ▸ held)
      rw [space] at found
      refine ⟨y, found, trivial, (store_other fun inside => h ?_).trans old⟩
      have ⟨_, k, small, found'⟩ := b.stored short inside
      have e := apart _ _ _ _ _ found found'
      rw [← b.flat k (by omega)] at e
      rw [BitVec.eq_of_toNat_eq e, ConLecheX86.Start.sub_add_ofNat (by omega)]
      exact small
  · intro x there own
    rw [space', rights']
    have := rel.write x ((domain x).1 there) own
    rwa [space, rights_] at this
end

end Agree
