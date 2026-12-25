module

public import Agree.Instructions

/-!
# One instruction cycle of a process

The instruction files compare `Instr.dispatch` with `Operation.interp`. A processor does more: it
fetches bytes from memory, decodes them, and only then runs the instruction. `cycle_lands` carries
the comparison over to that whole cycle of Rattle's model. `Wp.kept` says that no cycle changes a
byte that the thread may not write, such as a byte of code.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Operation)

variable {s : WpEnv} {W : BitVec 64 → Prop} {p : Std.Rco Int64} {k : MachineData} {r : Regs}
  {m : Contents} {post : Kraken.MachineState MachineData → Prop}

/-! ## Bytes that may not be written -/

/-- Memory has changed only where the thread may write. -/
def KeptFrom (f : Footprint) (m m' : Contents) : Prop := ∀ a, ¬ f.writable a → m'.get a = m.get a

theorem KeptFrom.refl {f : Footprint} : KeptFrom f m m := fun _ _ => rfl

theorem KeptFrom.trans {f : Footprint} {m₁ m₂ m₃ : Contents} (h : KeptFrom f m₁ m₂)
    (h' : KeptFrom f m₂ m₃) : KeptFrom f m₁ m₃ := fun a no => (h' a no).trans (h a no)

theorem get_write_outside {bytes : Bytes} {a : PAddr} (no : a ∉ bytes.loc) :
    (m.write bytes).get a = m.get a := by
  rw [Contents.get_write, written_outside no]

/-- Code stays where it is and as it is. -/
theorem KeptFrom.code {space : AddressSpace} {f : Footprint} {m' : Contents} (kept : KeptFrom f m m')
    (valid : f.Valid) {la : Nat} {bytes : List Byte} (h : PointsTo space f m .execute la bytes) :
    PointsTo space f m' .execute la bytes :=
  h.congr fun _ a _ _ allowed => kept a (valid a allowed).2

theorem KeptFrom.write {f : Footprint} {bytes : Bytes} (own : f.Writes bytes.loc) :
    KeptFrom f m (m.write bytes) := by
  intro a no
  exact get_write_outside fun h => no (own a h)

/-- Whatever a run may do, it keeps the bytes that the thread may not write. -/
theorem Wp.kept {α : Type} {h : UserConfig} {space : AddressSpace} {f : Footprint}
    {Q : α → InstrState → Prop} {E : Exception → InstrState → Prop} {t : Prog α} {x : InstrState}
    {m₀ : Contents} (w : User.Wp h space f Q E t x) (kept : KeptFrom f m₀ x.mem) :
    User.Wp h space f (fun a y => Q a y ∧ KeptFrom f m₀ y.mem) E t x := by
  induction t generalizing x with
  | ret => exact ⟨w, kept⟩
  | exit e => cases e <;> exact w
  | ask q rest ih =>
    refine ⟨w.1, ?_⟩
    have w := w.2
    cases q
    case any => exact fun a b => ih a (w a b) kept
    case choice => exact fun b ok => ih b (w b ok) kept
    case translate => exact ⟨ih _ w.1 kept, fun a => ih _ (w.2.1 a) kept, fun a b => ih _ (w.2.2 a b) kept⟩
    case load => exact w.imp (.imp_right fun w a b => ih _ (w a b) kept) fun w a => ih _ (w a) kept
    case fetch => exact ⟨w.1, ih _ w.2 kept⟩
    case store => exact ⟨w.1, ih _ w.2 (kept.trans (.write w.1))⟩
    case rmw l loc g =>
      refine ⟨w.1, fun a b => ih _ (w.2 a b) (kept.trans (.write fun c h => w.1 c ?_))⟩
      rwa [Loc.place_loc] at h
    case fence | persist => exact ih _ w kept
    case platform q => exact PlatformWp.mono w fun a w => ih a w kept
    all_goals exact fun a => ih _ (w a) kept

/-- The same rights, but to write only bytes that have an address. -/
def mapped (space : AddressSpace) (f : Footprint) : Footprint :=
  { f with writable := fun a => f.writable a ∧ ∃ kind la, space.lookup kind la = some a }

theorem ReqWp.widen {h : UserConfig} {space space' : AddressSpace} {f : Footprint} {x : InstrState}
    {q : Req} {P : q.Ans → InstrState → Prop} (w : ReqWp h space (mapped space' f) x q P) :
    ReqWp h space f x q P := by
  cases q
  case store => exact ⟨fun a m => (w.1 a m).1, w.2⟩
  case rmw => exact ⟨fun a m => (w.1 a m).1, w.2⟩
  all_goals exact w

/-- A run that is right with fewer rights is right. -/
theorem Wp.widen {α : Type} {h : UserConfig} {space space' : AddressSpace} {f : Footprint}
    {Q : α → InstrState → Prop} {E : Exception → InstrState → Prop} {t : Prog α} {x : InstrState}
    (w : User.Wp h space (mapped space' f) Q E t x) : User.Wp h space f Q E t x := by
  induction t generalizing x with
  | ret => exact w
  | exit e => cases e <;> exact w
  | ask q rest ih => exact ⟨w.1, ReqWp.widen (w.2.mono fun a y => ih a)⟩

/-! ## The cycle -/

/-- Rattle's instruction `i` at the addresses `p`, run from a state that agrees with `k`, ends in a
state that agrees with one that `post` allows. `left` says which flags a page fault may leave
behind. -/
def Lands (W : BitVec 64 → Prop) (p : Std.Rco Int64) (i : Instr) (left : Flags → Flags → Prop)
    (k : MachineData) (post : Kraken.MachineState MachineData → Prop) : Prop :=
  ∀ (s : WpEnv) (late : Flags → Prop) (r : Regs) (x : InstrState), At s late W p r x k r x →
    (∀ f, left r.flags f → late f) → s.Runs i.dispatch r x fun _ r' y => Ends s W post r x r' y

/-- The agreement of single instructions gives what the cycle needs. -/
theorem CoversWhen.lands [Labels] {w : Width} {op : Operation w} {i : Instr}
    {pre : MachineData → Prop} (c : CoversWhen pre p op i) (ok : pre k)
    (a : Allows W post (outcomes op p k)) : Lands W p i (LeftBehind op) k post :=
  fun s late r x h left => c s late W post k r x ok h left a

/-- **One cycle of Rattle's processor**, from the bytes at RIP. The registers and memory agree with
Kraken's state `k`, and the bytes at RIP decode to `i`. Then the cycle does not get stuck, writes
only bytes in `W`, and ends in a state that agrees with one that `post` allows. -/
theorem cycle_lands {i : Instr} {bytes : List Byte} {subset : InstrSet}
    {left : Flags → Flags → Prop} (lands : Lands W p i left k post)
    (start : s.env.start = r) (o : Ordinary s.config r) (apart : s.space.Apart)
    (within : subset r bytes (some i) = true) (low : r.rip.toNat + bytes.length ≤ 2 ^ 47)
    (code : PointsTo s.space s.footprint m .execute r.rip.toNat bytes)
    (decodes : Decodes s.env.cpu bytes i) (rel : Rel s W k (intRegs r.user) m)
    (next : r.rip + Bits.ofNat 64 bytes.length = p.upper.toBitVec)
    (restarts : ∀ f la acc cause, f = r.flags ∨ left r.flags f →
      (s.space.lookup acc.kind la.toNat).isSome →
      s.onFault (.pageFault la acc cause) ⟨{ r with flags := f }, m, true⟩) :
    s.Wp ((cycleWithin subset).run s.env.cpu r) ⟨r, m, false⟩ fun r' y =>
      Ends s W post { r with user := fetched r.user bytes.length } ⟨r, m, false⟩ r' y := by
  have again : s.Restarts ⟨r, m, false⟩ := fun la acc cause => restarts _ la acc cause (.inl rfl)
  refine WpEnv.Wp.cycle within start o rfl low code decodes again ?_
  have at_ : At s (fun f => f = r.flags ∨ left r.flags f) W p
      { r with user := fetched r.user bytes.length } ⟨r, m, false⟩ k
      { r with user := fetched r.user bytes.length } ⟨r, m, false⟩ :=
    ⟨⟨o.fetched _, rfl, rfl, ⟨rel.gpr, rel.flags, rel.mem⟩, next⟩,
      ⟨apart, o.user, o.hidden, .inl rfl, restarts⟩⟩
  refine (lands s _ _ _ at_ fun f l => .inr l).mono fun _ r' y e => ⟨?_, e⟩
  rw [e.only]
  exact o.user.noStep

end Agree
