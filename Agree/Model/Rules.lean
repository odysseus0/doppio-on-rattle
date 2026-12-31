module

public import Agree.Model.Operand

/-!
# Rules for the parts of an instruction

`At` says that the two models are at the same point of an instruction. Each rule takes a step in
Rattle's model, given what Kraken's model allows, and hands on states that agree.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.Sem X86.Insn
open Kraken (Labels)
open Kraken.X64 (Width MachineData Effects RegOrMem AddrExpr Operand StatusFlags)

variable {s : WpEnv} {late : Flags → Prop} {W : BitVec 64 → Prop} {p : Std.Rco Int64}
  {r₀ r : Regs} {x₀ x : InstrState} {k : MachineData} {w : Width}
  {post : Kraken.MachineState MachineData → Prop}

/-- A choice that the model leaves to the processor. -/
theorem Runs.shows {d : Choice} {Q : Bool → Regs → InstrState → Prop} (K : ∀ b, Q b r x) :
    s.Runs (Sem.shows d) r x Q := ⟨trivial, fun b _ => K b⟩

/-- Locate an operand again, and run `keep` before a fault. -/
theorem runs_faultLate {α : Type} {m : Sem α} {t : Prog α} {P : α → Prop} {keep : Sem Unit}
    (e : m s.env r = t.bind fun a => .ret (a, r)) (f : ∀ {l}, Finds s x.saved l P t)
    {Q : Unit → Regs → InstrState → Prop}
    (fault : ∀ y la acc cause, y.saved = x.saved → y.mem = x.mem → y.delayed = true →
      (s.space.lookup acc.kind la.toNat).isSome →
      s.Runs (do keep; Sem.raise (.pageFault la acc cause)) r y Q)
    (K : ∀ y, y.saved = x.saved → y.mem = x.mem → Q () r y) :
    s.Runs (Sem.beforeFault (Sem.void m) keep) r x Q := by
  have whole : Finds s x.saved x.delayed (· = ((), r))
      (((do return (← Sem.void m, ← Sem.regs) : Sem (Unit × Regs)) s.env r).bind
        fun y => .ret y.1) := by
    refine .bind' (P := (· = (((), r), r))) (.bind' (P := (· = ((), r))) (.bind' (P := (·.2 = r)) ?_
      fun y h => .ret (by rw [← h])) fun y h => ?_) fun y h => ?_
    · rw [e]
      exact .bind' f fun a _ => .ret rfl
    · subst h; exact .ret rfl
    · subst h; exact .ret rfl
  refine .bind (.bind (.done rfl (.lift (.mono whole.wp_attempt ?_))))
  rintro (e | v) y ⟨saved, mem, h⟩
  · obtain ⟨late, la, acc, cause, rfl, found⟩ := h
    exact fault y la acc cause saved mem late found
  · obtain rfl : v = ((), r) := h
    exact K y saved mem

/-- The models agree at a point inside an instruction that began at `r₀` and `x₀`. -/
structure Held (s : WpEnv) (W : BitVec 64 → Prop) (p : Std.Rco Int64)
    (r₀ : Regs) (x₀ : InstrState) (k : MachineData) (r : Regs) (x : InstrState) : Prop where
  ordinary : Ordinary s.config r₀
  saved : x.saved = x₀.saved
  only : r = withIntRegs r₀ (intRegs r.user)
  rel : Rel s W k (intRegs r.user) x.mem
  rip : r.rip = p.upper.toBitVec

/-- As `Held`, and nothing has been stored yet, so that a page fault still starts the instruction
again. -/
structure At (s : WpEnv) (late : Flags → Prop) (W : BitVec 64 → Prop) (p : Std.Rco Int64)
    (r₀ : Regs) (x₀ : InstrState) (k : MachineData) (r : Regs) (x : InstrState) : Prop extends
    Held s W p r₀ x₀ k r x where
  setting : Setting s late x

namespace Held

theorem ord (h : Held s W p r₀ x₀ k r x) : Ordinary s.config r := by
  have o := h.ordinary
  rw [h.only]
  exact ⟨⟨o.user.code, o.user.noStep, o.user.noAlignment, o.user.keys, o.user.data, o.user.base⟩,
    o.system, o.hidden⟩

theorem setGprs (h : Held s W p r₀ x₀ k r x) {g : Table Gpr U64} {regs : Kraken.X64.Reg64s}
    (e : ∀ b, g.get (gpr b) = regs.get64 b) :
    Held s W p r₀ x₀ { k with regs } { r with gpr := g } x :=
  ⟨h.ordinary, h.saved, by rw [h.only]; rfl, ⟨e, h.rel.flags, h.rel.mem⟩, h.rip⟩

theorem setFlags (h : Held s W p r₀ x₀ k r x) {f : Flags} {status : StatusFlags}
    (e : f = flagsOf status k.df) :
    Held s W p r₀ x₀ { k with status } { r with flags := f } x :=
  ⟨h.ordinary, h.saved, by rw [h.only]; rfl, ⟨h.rel.gpr, e, h.rel.mem⟩, h.rip⟩

/-! ## Registers -/

theorem readReg (h : Held s W p r₀ x₀ k r x) (g : Kraken.X64.Reg w)
    {Q : Bits (size w).bits → Regs → InstrState → Prop} (K : Q (word (k.regs.get g)) r x) :
    s.Runs (Insn.readReg (reg g)) r x Q :=
  .done (read_register g h.rel.gpr) K

theorem writeReg (h : Held s W p r₀ x₀ k r x) (g : Kraken.X64.Reg w) (v : BitVec w.bits)
    {Q : Unit → Regs → InstrState → Prop}
    (K : ∀ r', Held s W p r₀ x₀ (k.setReg g v) r' x → Q () r' x) :
    s.Runs (Insn.writeReg (reg g) (word v)) r x Q := by
  have ⟨g', done, agree⟩ := write_register (env := s.env) g v h.rel.gpr
  exact .done done (K _ (h.setGprs agree))

end Held

namespace At

theorem same {y : InstrState} (h : At s late W p r₀ x₀ k r x) (saved : y.saved = x.saved)
    (mem : y.mem = x.mem) : At s late W p r₀ x₀ k r y :=
  ⟨⟨h.ordinary, saved.trans h.saved, h.only, mem ▸ h.rel, h.rip⟩, h.setting.same saved mem⟩

/-! ## Memory -/

variable [Labels] {e : AddrExpr}

theorem locateMem (h : At s late W p r₀ x₀ k r x) (ok : Encodable e) {kind : AccessKind} {n : Nat}
    (shadow : kind = .read ∨ kind = .write)
    (use : Usable s.space kind ((e.interp k.regs p).zeroExtend 64).toNat n) (pos : 0 < n)
    (small : n ≤ 64) {Q : Loc → Regs → InstrState → Prop}
    (K : ∀ loc y, Located s.space kind ((e.interp k.regs p).zeroExtend 64).toNat n loc →
      At s late W p r₀ x₀ k r y → y.mem = x.mem → Q loc r y) :
    s.Runs (Insn.locateMem (address p e) n kind) r x Q := by
  refine .bind (.done (effective ok h.rel.gpr h.rip) ?_)
  exact runs_locate h.ord h.setting.plain h.setting.again (unbased (segment_cases e)) shadow use pos
    small fun loc y found saved mem => K loc y found (h.same saved mem) mem

theorem loadLoc {addr : BitVec 64} {v : w.type} {loc : Loc} (h : At s late W p r₀ x₀ k r x)
    (here : Value k.dmem addr w v)
    (l : ∀ i, i < w.bytes → loc[i]? = s.space.lookup .read (addr.toNat + i))
    (length : loc.length = w.bytes) {Q : Bits (size w).bits → Regs → InstrState → Prop}
    (K : ∀ y, At s late W p r₀ x₀ k r y → y.mem = x.mem → Q (word v) r y) :
    s.Runs (Sem.load (size w).bits loc) r x Q := by
  have ⟨permits, stable, value⟩ := h.rel.mem.loads here l length
  refine .bind (.done rfl (.lift (wp_load ?_ permits stable h.setting.again fun y saved mem => ?_)))
  · rw [bits_size, length, bits_bytes]
  · exact value ▸ K y (h.same saved mem) mem

theorem readMem (h : At s late W p r₀ x₀ k r x) (ok : Encodable e)
    {ret : w.type → MachineData → Effects}
    (a : Allows W post (k.load ((e.interp k.regs p).zeroExtend 64) w ret))
    {Q : Bits (size w).bits → Regs → InstrState → Prop}
    (K : ∀ v y, At s late W p r₀ x₀ k r y → Allows W post (ret v k) → Q (word v) r y) :
    s.Runs (Insn.readMem (size w) (address p e)) r x Q := by
  have ⟨v, here, a⟩ := a.load
  have ⟨pos, small⟩ := bytes_small w
  refine .bind (h.locateMem ok (.inl rfl) (h.rel.mem.usable_read here) (by rwa [bytes_size])
    (by rw [bytes_size]; omega) fun loc y found h' mem => ?_)
  have length := found.length
  rw [bytes_size] at found length
  exact h'.loadLoc here (fun i lt => found.get lt) length fun z h'' _ => K v z h'' a

theorem storeLoc {addr : BitVec 64} {v v' : w.type} {loc : Loc} (h : At s late W p r₀ x₀ k r x)
    (here : Value k.dmem addr w v') (own : ∀ i, i < w.bytes → W (addr + BitVec.ofNat 64 i))
    (found : Located s.space .write addr.toNat (size w).bytes loc)
    {Q : Unit → Regs → InstrState → Prop}
    (K : ∀ y, Held s W p r₀ x₀ { k with dmem := Mem.storeInt k.dmem addr w.bytes v.toInt } r y →
      Q () r y) : s.Runs (Sem.store loc (word v)) r x Q := by
  have ⟨l, permits, writes⟩ := h.rel.mem.owned here own found
  have length := found.length
  rw [bytes_size] at length
  refine .bind (.done rfl (.lift (wp_store ?_ (found.nodup h.setting.apart) permits writes
    h.setting.again fun y saved stored => K y ?_)))
  · rw [bits_size]; cases w <;> decide
  · exact ⟨h.ordinary, saved.trans h.saved, h.only,
      ⟨h.rel.gpr, h.rel.flags, h.rel.mem.stores h.setting.apart here l length stored⟩, h.rip⟩

/-! ## Registers or memory -/

end At

section
variable [Labels]

def regMem (p : Std.Rco Int64) : RegOrMem w → RegMem (size w)
  | .reg g => .reg (reg g)
  | .mem e => .mem (address p e)

/-- An operand in memory has an encoding. -/
def Fine : RegOrMem w → Prop
  | .reg _ => True
  | .mem e => Encodable e

variable {late : Flags → Prop}

theorem At.read (h : At s late W p r₀ x₀ k r x) {o : RegOrMem w} (ok : Fine o)
    {ret : w.type → MachineData → Effects} (a : Allows W post (o.interp k p ret))
    {Q : Bits (size w).bits → Regs → InstrState → Prop}
    (K : ∀ v y, At s late W p r₀ x₀ k r y → Allows W post (ret v k) → Q (word v) r y) :
    s.Runs (regMem p o).read r x Q := by
  cases o with
  | reg g => exact h.readReg g (K _ _ h a)
  | mem e => exact h.readMem ok a K

theorem own_of {addr : BitVec 64} {d : DataMem} {v : w.type} {m : Contents}
    (rel : MemRel s W d m) (here : Value d addr w v)
    (own : addr.toNat + w.bytes ≤ 2 ^ 64 → ∀ x : BitVec 64, addr.toNat ≤ x.toNat →
      x.toNat < addr.toNat + w.bytes → W x) : ∀ i, i < w.bytes → W (addr + BitVec.ofNat 64 i) := by
  have ⟨low, sum⟩ := rel.low_range here
  intro i h
  exact own (by omega) _ (by rw [sum i h]; omega) (by rw [sum i h]; omega)

theorem At.write (h : At s late W p r₀ x₀ k r x) {o : RegOrMem w} (ok : Fine o) {v : w.type}
    {ret : MachineData → Effects} (a : Allows W post (k.set o v p ret))
    {Q : Unit → Regs → InstrState → Prop}
    (K : ∀ k' r' y, Held s W p r₀ x₀ k' r' y → k'.status = k.status → Allows W post (ret k') →
      Q () r' y) :
    s.Runs ((regMem p o).write (word v)) r x Q := by
  cases o with
  | reg g => exact h.writeReg g v fun r' h' => K _ r' _ h' rfl a
  | mem e =>
    have ⟨⟨v', here⟩, own, a⟩ := Allows.store a
    have own := own_of h.rel.mem here own
    have ⟨pos, small⟩ := bytes_small w
    refine .bind (h.locateMem ok (.inr rfl) (h.rel.mem.usable_write here own)
      (by rwa [bytes_size]) (by rw [bytes_size]; omega) fun loc y found h' mem => ?_)
    exact h'.storeLoc here own found fun z h'' => K _ r z h'' rfl a

/-- Kraken's model sets the flags before it writes the result, and leaves some of them open. `T v`
says which flags are possible for the old value `v`. Rattle's model writes the result first. -/
theorem At.modify (h : At s late W p r₀ x₀ k r x) {o : RegOrMem w} (ok : Fine o)
    {ret : w.type → MachineData → Effects} (a : Allows W post (o.interp k p ret))
    {f : Bits (size w).bits → Bits (size w).bits} {g : w.type → w.type}
    (same : ∀ v, f (word v) = word (g v)) {T : w.type → StatusFlags → Prop}
    {next : MachineData → Effects} (some : ∀ v, ∃ t, T v t)
    (step : ∀ v, Allows W post (ret v k) → ∀ t, T v t →
      Allows W post (MachineData.set { k with status := t } o (g v) p next))
    {Q : Bits (size w).bits → Regs → InstrState → Prop}
    (K : ∀ v k' r' y, Held s W p r₀ x₀ k' r' y → k'.status = k.status → k'.df = k.df →
      (∀ t, T v t → Allows W post (next { k' with status := t })) → Q (word v) r' y) :
    s.Runs (((regMem p o).rmwDest .unlocked).modify f) r x Q := by
  cases o with
  | reg g' =>
    refine .bind (h.readReg g' (.bind ?_))
    rw [same]
    refine h.writeReg g' _ fun r' h' => ?_
    exact .done rfl (K _ _ r' _ h' rfl rfl fun t possible => step _ a t possible)
  | mem e =>
    have ⟨v, here, a⟩ := Allows.load a
    have ⟨t, possible⟩ := some v
    have ⟨_, own, _⟩ := Allows.store (step v a t possible)
    have own := own_of h.rel.mem here own
    have ⟨pos, small⟩ := bytes_small w
    have pos' : 0 < (size w).bytes := by rwa [bytes_size]
    have small' : (size w).bytes ≤ 64 := by rw [bytes_size]; omega
    have find {y} (h : At s late W p r₀ x₀ k r y) {Q}
        (K : ∀ loc z, Located s.space .write ((e.interp k.regs p).zeroExtend 64).toNat
          (size w).bytes loc → At s late W p r₀ x₀ k r z → z.mem = y.mem → Q loc r z) :
        s.Runs (Insn.locateMem (address p e) (size w).bytes .write) r y Q :=
      h.locateMem ok (.inr rfl) (h.rel.mem.usable_write here own) pos' small' K
    refine .bind (find h fun loc y found h' _ => .bind ?_)
    have length := found.length
    rw [bytes_size] at length
    refine h'.loadLoc here (h'.rel.mem.owned here own found).1 length fun z h'' _ => ?_
    have save {loc y} (h : At s late W p r₀ x₀ k r y)
        (found : Located s.space .write ((e.interp k.regs p).zeroExtend 64).toNat (size w).bytes loc) :
        s.Runs (do Sem.store loc (f (word v)); pure (word v)) r y Q := by
      rw [same]
      refine .bind (h.storeLoc here own found fun z h' => .done rfl (K _ _ _ _ h' rfl rfl ?_))
      exact fun t possible => (Allows.store (step v a t possible)).2.2
    refine .bind (Runs.shows fun twice => ?_)
    cases twice
    · exact save h'' found
    · exact .bind (find h'' fun loc' z' found' h₃ _ => save h₃ found')

/-- An update of memory may fault once the flags of its result are written. -/
theorem At.flagsFirst (h : At s late W p r₀ x₀ k r x) {o : RegOrMem w} (ok : Fine o)
    {ret : w.type → MachineData → Effects} (a : Allows W post (o.interp k p ret))
    (own : ∀ e, o = .mem e → ∀ i, i < w.bytes →
      W ((e.interp k.regs p).zeroExtend 64 + BitVec.ofNat 64 i))
    {flags : Bits (size w).bits → Sem Unit}
    (quiet : ∀ v y, s.Runs (flags (word v)) r y fun _ r' z => z = y ∧
      ∃ f, late f ∧ r' = { r with flags := f })
    {Q : Unit → Regs → InstrState → Prop} (K : ∀ y, At s late W p r₀ x₀ k r y → Q () r y) :
    s.Runs (((regMem p o).rmwDest .unlocked).flagsFirst flags) r x Q := by
  cases o with
  | reg g => exact K _ h
  | mem e =>
    refine .bind (Runs.shows fun early => ?_)
    cases early
    · exact K _ h
    have ⟨v, here, a⟩ := Allows.load a
    have own := own e rfl
    have ⟨pos, small⟩ := bytes_small w
    have pos' : 0 < (size w).bytes := by rwa [bytes_size]
    have small' : (size w).bytes ≤ 64 := by rw [bytes_size]; omega
    refine .bind (h.locateMem ok (.inr rfl) (h.rel.mem.usable_write here own) pos' small'
      fun loc y found h' _ => .bind ?_)
    have length := found.length
    rw [bytes_size] at length
    refine h'.loadLoc here (h'.rel.mem.owned here own found).1 length fun z h'' _ => ?_
    have use := h''.rel.mem.usable_write here own
    refine runs_faultLate (bind_done (effective ok h''.rel.gpr h''.rip)
      (locate_eq h''.ord (unbased (segment_cases e)) use pos'))
      (finds_locate h''.setting.plain (.inr rfl) use pos' small') (fun u la acc cause saved mem late
        found => ?_) fun u saved mem => K _ (h''.same saved mem)
    refine .bind (.bind (.mono (quiet v u) ?_))
    rintro _ r' _ ⟨rfl, f, ok, rfl⟩
    have t := h''.setting.same saved mem
    refine .bind (.done rfl (.bind ⟨⟨rfl, ⟨t.calm, ?_⟩, ⟨rfl, rfl, t.plain.data⟩, ⟨rfl, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl⟩⟩, ?_⟩))
    · have kept : ∀ o, RestoreKept o o := fun o => by
        cases o with
        | none => trivial
        | some i => exact .inr ⟨i.components, rfl, fun _ => id⟩
      exact kept _
    · have again := t.restarts f la acc cause ok found
      rw [← late] at again
      exact again

end
end Agree
