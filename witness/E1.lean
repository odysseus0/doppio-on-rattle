import Agree.Scan
open X86 X86.User X86.Sem Agree
open Kraken.X64 (Reg64 Reg64s MachineData StatusFlags)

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
#print axioms at_of_ordinary
