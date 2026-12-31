import Agree.Instr.Scan

/-!
# Why the relation speaks of restarts

An update of memory may write its flags and then fault. The kernel then starts it again, with those flags. `Covers`
asks that the flags that may be left behind (`LeftBehind`) are among those that the setting allows (`late`).

* `setting_of_restarts`: Rattle's own `Restarts` gives only that the flags are as before.
* `left_behind_needs_more`, `restarts_all_flags`: that is not enough for an update of memory, which may leave any
  flags.
* `add_ignores_flags`: for `add` this does no harm, since Kraken's `add` does not depend on the flags before it.
* `shl_zero_keeps_flags`: for a shift by zero it would, since the flags left behind would stay.
-/

open X86 X86.User X86.Sem Agree
open Kraken.X64 (MachineData StatusFlags Operation RegOrMem Operand AddrExpr Width ShiftCountExpr)

theorem setting_of_restarts (s : WpEnv) (x : InstrState) (apart : s.space.Apart)
    (plain : Plain x.saved.user) (calm : NothingPending x.saved.hidden)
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

section
variable [Kraken.Labels]

theorem add_ignores_flags {w : Width} (e : AddrExpr) (g : Kraken.X64.Reg w) (p : Std.Rco Int64)
    (k : MachineData) (t : StatusFlags) :
    outcomes (.add (.mem e) (.regOrMem (.reg g))) p { k with status := t } =
      outcomes (.add (.mem e) (.regOrMem (.reg g))) p k := by
  unfold outcomes Operation.interp
  simp only [Operand.interp, RegOrMem.interp, MachineData.load, MachineData.set, MachineData.store]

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
  simp only [beq_self_eq_true, ite_true] at a
  simp only [MachineData.set] at a
  exact (Allows.store (show Allows W _ (MachineData.store { k with status := t } _ v _) from a)).2.2
end
