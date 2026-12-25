import Agree.Scan
open X86 X86.User X86.Sem Agree
open Kraken.X64 (Reg64 Reg64s MachineData StatusFlags Operation RegOrMem Operand AddrExpr Width)

/-! E4: with Rattle's own `Restarts`, the only `late` one gets for free is "the flags are unchanged". -/
theorem setting_of_restarts (s : WpEnv) (x : InstrState) (apart : s.space.Apart)
    (plain : Plain x.saved.user) (calm : NothingPending x.saved.hidden) (d : x.delayed = false)
    (restarts : s.Restarts x) : Setting s (· = x.saved.flags) x := by
  refine ⟨apart, plain, calm, rfl, ?_⟩
  rintro f la acc cause rfl found
  exact restarts la acc cause found

/-- ... and then the hypothesis of `Covers` about `LeftBehind` is false for an update of memory. -/
theorem left_behind_needs_more {w : Width} (e : AddrExpr) (o : Operand w) (old : Flags) :
    ¬ ∀ f, LeftBehind (.add (.mem e) o) old f → f = old := by
  intro h
  have := h { old with cf := !old.cf } rfl
  have := congrArg Flags.cf this
  cases hc : old.cf <;> simp [hc] at this

/-- For any `late` that satisfies that hypothesis, `Setting.restarts` asks that the fault handler
accept the instruction with every arithmetic flag changed. -/
theorem restarts_all_flags {w : Width} (e : AddrExpr) (o : Operand w) (s : WpEnv) (late : Flags → Prop)
    (x : InstrState) (r : Regs) (t : Setting s late x)
    (left : ∀ f, LeftBehind (.add (.mem e) o) r.flags f → late f) :
    ∀ cf pf af zf sf of la acc cause, (s.space.lookup acc.kind la.toNat).isSome →
      s.onFault (.pageFault la acc cause)
        ⟨{ x.saved with flags := ⟨cf, pf, af, zf, sf, of, r.flags.df⟩ }, x.mem, true⟩ :=
  fun _ _ _ _ _ _ la acc cause found => t.restarts _ la acc cause (left _ rfl) found

/-! E5: Kraken's `add` to memory does not depend on the flags before it. -/
section
variable [Kraken.Labels]
theorem add_ignores_flags {w : Width} (e : AddrExpr) (g : Kraken.X64.Reg w) (p : Std.Rco Int64)
    (k : MachineData) (t : StatusFlags) :
    outcomes (.add (.mem e) (.regOrMem (.reg g))) p { k with status := t } =
      outcomes (.add (.mem e) (.regOrMem (.reg g))) p k := by
  unfold outcomes Operation.interp
  simp only [Operand.interp, RegOrMem.interp, MachineData.load, MachineData.set, MachineData.store]
end
#print axioms add_ignores_flags

section
variable [Kraken.Labels]
open Kraken.X64 (ShiftCountExpr)
/-- A shift of memory by a count of zero passes the old flags on, so it is not indifferent to flags
that a fault left behind. -/
theorem shl_zero_keeps_flags {w : Width} (e : AddrExpr) (p : Std.Rco Int64) (k : MachineData)
    (t : StatusFlags) (W : BitVec 64 → Prop)
    (a : Allows W (fun m => m.data.status = k.status)
      (outcomes (w := w) (.shl (.mem e) (.imm8 (.int64 0))) p { k with status := t })) :
    t = k.status := by
  unfold outcomes at a
  unfold Operation.interp at a
  dsimp only [RegOrMem.interp] at a
  obtain ⟨v, -, a⟩ := Allows.load a
  have z : (ShiftCountExpr.imm8 (.int64 0)).interpMasked { k with status := t } p w = 0 := by
    cases w <;> simp [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, Kraken.X64.ConstExpr.interp!, BitVec.take]
  dsimp only at a
  rw [z] at a
  simp only [beq_self_eq_true, if_true] at a
  simp only [MachineData.set] at a
  exact (Allows.store (show Allows W _ (MachineData.store { k with status := t } _ v _) from a)).2.2
end

/-! E6: `bsr_differs` is not vacuous: every ordinary state of a machine whose profile admits the
choice gives a counterexample. -/
def regsOf (g : Table Gpr U64) : Reg64s :=
  { rax := ⟨g.get .rax⟩, rbx := ⟨g.get .rbx⟩, rcx := ⟨g.get .rcx⟩, rdx := ⟨g.get .rdx⟩,
    rsi := ⟨g.get .rsi⟩, rdi := ⟨g.get .rdi⟩, rsp := ⟨g.get .rsp⟩, rbp := ⟨g.get .rbp⟩,
    r8 := ⟨g.get .r8⟩, r9 := ⟨g.get .r9⟩, r10 := ⟨g.get .r10⟩, r11 := ⟨g.get .r11⟩,
    r12 := ⟨g.get .r12⟩, r13 := ⟨g.get .r13⟩, r14 := ⟨g.get .r14⟩, r15 := ⟨g.get .r15⟩ }
def kOf (r : Regs) : MachineData :=
  { regs := regsOf r.gpr, status := statusOf r.flags, df := r.flags.df, dmem := ∅ }
def envOf (h : UserConfig) (fp : Footprint) (e : Env) : WpEnv :=
  ⟨h, Table.const none, fp, fun _ _ => True, e⟩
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
#print axioms bsr_differs_of_ordinary
#print axioms shl_zero_keeps_flags
