import Agree.Scan
open X86 X86.User X86.Sem Agree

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
  · rw [if_pos e] at h
    simp only [Option.filter_some] at h
    split at h
    · simp at h; exact ⟨e, h.symm⟩
    · simp at h
  · rw [if_neg e] at h; simp at h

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
#print axioms memRel1
