import Agree.Instr.Scan

/-!
# States at which the two models agree

A theorem about all states that agree says nothing if there are none. Here are some.

* `at_of_ordinary`: every ordinary state of Rattle's model agrees with a state of Kraken's that has no memory.
* `memRel1`: a byte in Kraken's memory agrees with a page of Rattle's.
* `bsr_differs_of_ordinary`: so `bsr_differs` has a counterexample at every ordinary state of a processor that may
  clear the upper half when `bsr` finds no one.
-/

open X86 X86.User X86.Sem Agree
open Kraken.X64 (Reg64 Reg64s MachineData StatusFlags)

/-! ## Any registers, and no memory -/

def regsOf (g : Table Gpr U64) : Reg64s :=
  { rax := ⟨g.get .rax⟩, rbx := ⟨g.get .rbx⟩, rcx := ⟨g.get .rcx⟩, rdx := ⟨g.get .rdx⟩,
    rsi := ⟨g.get .rsi⟩, rdi := ⟨g.get .rdi⟩, rsp := ⟨g.get .rsp⟩, rbp := ⟨g.get .rbp⟩,
    r8 := ⟨g.get .r8⟩, r9 := ⟨g.get .r9⟩, r10 := ⟨g.get .r10⟩, r11 := ⟨g.get .r11⟩,
    r12 := ⟨g.get .r12⟩, r13 := ⟨g.get .r13⟩, r14 := ⟨g.get .r14⟩, r15 := ⟨g.get .r15⟩ }

def kOf (r : Regs) : MachineData :=
  { regs := regsOf r.gpr, status := statusOf r.flags, df := r.flags.df, dmem := ∅ }

def envOf (h : UserConfig) (fp : Footprint) (e : Env) : WpEnv :=
  ⟨h, Table.const none, fp, fun _ _ => True, e⟩

/-- Any ordinary state of Rattle's model is the start of an instruction at which the models agree,
with an empty Kraken memory. -/
theorem at_of_ordinary (h : UserConfig) (fp : Footprint) (e : Env) (r : Regs) (m : Contents)
    (o : Ordinary h r) (lower : Int64) (late : Flags → Prop) (ok : late r.flags)
    (W : BitVec 64 → Prop) :
    At (envOf h fp e) late W ⟨lower, Int64.ofBitVec r.rip⟩ r ⟨r, m, false⟩ (kOf r) r ⟨r, m, false⟩ := by
  refine ⟨⟨o, rfl, rfl, ⟨?_, rfl, ?_⟩, rfl⟩, ?_⟩
  · intro g; cases g <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro la hla; simp [kOf] at hla
    · intro la b hb; simp [kOf] at hb
    · intro la hla; simp [kOf] at hla
  · refine ⟨?_, o.user, o.hidden, ok, fun _ _ _ _ _ _ => trivial⟩
    intro kind kind' la la' a h1; simp [envOf, AddressSpace.lookup] at h1

/-! ## One byte of memory -/

def space1 : AddressSpace :=
  Table.ofFn fun pg => if pg = 16 then some ⟨5, true, true, false, none⟩ else none
def fp1 : Footprint := ⟨fun _ => True, fun _ => True, fun _ => False⟩
def d1 : DataMem := (∅ : DataMem).insert 0x10000#64 7
def m1 : Contents := Table.const 7#8

theorem lookup1 (kind : AccessKind) (la a : Nat) (h : space1.lookup kind la = some a) :
    la / 4096 = 16 ∧ a = 5 * 4096 + la % 4096 := by
  unfold AddressSpace.lookup space1 at h
  simp only [Table.get_ofFn] at h
  by_cases e : la / pageBytes = 16
  · rw [ite_eq_left e] at h
    simp only [Option.filter_some] at h
    split at h
    · simp at h; exact ⟨e, h.symm⟩
    · simp at h
  · rw [ite_eq_right e] at h; simp at h

theorem apart1 : space1.Apart := by
  intro kind kind' la la' a h h'
  have ⟨p, e⟩ := lookup1 _ _ _ h
  have ⟨p', e'⟩ := lookup1 _ _ _ h'
  omega

theorem fp1_valid : fp1.Valid := fun _ h => h.elim

theorem memRel1 (cfg : UserConfig) (onFault) (env : Env) :
    MemRel ⟨cfg, space1, fp1, onFault, env⟩ (fun _ => True) d1 m1 := by
  have found (kind : AccessKind) (ok : kind = .read ∨ kind = .write) :
      space1.lookup kind 65536 = some 20480 := by
    rcases ok with rfl | rfl <;> rfl
  have only (la : BitVec 64) (h : la ∈ d1) : la = 0x10000#64 := by
    rw [d1, Std.ExtHashMap.mem_insert] at h
    rcases h with h | h
    · exact (eq_of_beq h).symm
    · exact absurd h Std.ExtHashMap.not_mem_empty
  refine ⟨fun la h => ?_, fun la b h => ?_, fun la h _ => ?_⟩
  · rw [only la h]; decide
  · have := only la (Std.ExtHashMap.mem_iff_isSome_getElem?.2 (by rw [h]; rfl))
    subst this
    exact ⟨20480, found _ (.inl rfl), trivial, by
      have : d1[0x10000#64]? = some 7 := by rw [d1, Std.ExtHashMap.getElem?_insert_self]
      rw [this] at h; cases h; rfl⟩
  · rw [only la h]
    exact ⟨20480, found _ (.inl rfl), found _ (.inr rfl), trivial⟩

/-! ## `bsr` -/

theorem bsr_differs_of_ordinary [Kraken.Labels] (h : UserConfig) (fp : Footprint) (e : Env) (r : Regs)
    (m : Contents) (o : Ordinary h r)
    (choice : (h.cfg.profile .zeroScanClearsUpperHalf).admits true) (lower : Int64) :
    ¬ Covers ⟨lower, Int64.ofBitVec r.rip⟩ (.bsr (.low .rax .W32) (.reg (.low .rcx .W32)))
      (.bitOps (.scan .high .b32 .rax (.reg (.low .rcx)))) := by
  let r' : Regs := { r with gpr := (r.gpr.set .rax (1#64 <<< 32)).set .rcx 0#64 }
  have o' : Ordinary h r' :=
    ⟨⟨o.user.code, o.user.noStep, o.user.noAlignment, o.user.keys, o.user.data, o.user.base⟩,
      o.system, o.hidden⟩
  have a := at_of_ordinary h fp e r' m o' lower (fun _ => True) trivial (fun _ => True)
  exact bsr_differs (s := envOf h fp e) choice a (by rfl) (by show 2 ^ 32 ≤ (1#64 <<< 32).toNat; decide)
