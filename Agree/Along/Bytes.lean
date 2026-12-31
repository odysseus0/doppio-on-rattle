-- The lemmas under "A call of a routine" follow Doppio's proofs of `Placed.routine_runS` and `exit_runS`
-- (Doppio/Safe/Process.lean), Apache License 2.0, changed: they also say where each step is, and what else holds there.
module

public import Agree.Along.Copies
public import Doppio.Safe.Process

/-!
# What holds along every run of the bytes

`Along` says of a state of the process that the next instruction begins where the decoder arrives from the front of
its section, and that the return address of a `ret` is directly after a call. `along` proves that both hold at every
state of every run from the entry, from Doppio's theorem about the text in any layout.
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open Doppio Doppio.Bytes
open Agree.Decode (Boundary)
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start
open ConLecheX86.Start.Safe (AllS allS_iff osCallS touch touch_rax)
open Doppio.Machine (Fetch Routines movEax retq procStepS run)

variable {f : File} {code ro : Program}

/-- An instruction of the file begins at `pc`. -/
def StartsAt (f : File) (pc : Int64) : Prop :=
  ∃ s ∈ f.sections, ∃ o, Boundary s o ∧ o < s.size ∧ pc = s.at o

/-- `a` is the address directly after a `call` of the file. -/
def CallEnds (f : File) (a : Int64) : Prop :=
  ∃ s ∈ f.sections, ∃ (o n : Nat) (z w : Width) (t : RelRegOrMem), Boundary s o ∧ o + n ≤ s.size ∧
    decode (s.bytes o 15) = some (.instr (.regular z w (.call t)), n) ∧ a = s.at (o + n)

/-- **What holds at every state of a run.** -/
structure Along (f : File) (p : Proc) : Prop where
  starts : StartsAt f p.m.pc
  returns : ∀ {z w : Width} {next : Int64}, f.fetch p.m.pc = some (.instr (.regular z w .ret), next) →
    ∀ v : Int, Mem.loadInt p.m.data.dmem p.m.data.regs.rsp.toBitVec 8 = some v →
      CallEnds f (Int64.ofBitVec (BitVec.ofInt 64 v))

/-- A step of `Safety`, at a state for which this holds. -/
def stepAlong (f : File) (args : List (List UInt8)) (p0 p : Proc) (post : Proc → Prop) : Prop :=
  stepSafe f args p0 p post ∧ Along f p

/-- A `ret` goes to the address that it finds on the stack. -/
theorem returns_of_allS {L : Labels} {i : Instr} (hr : isRet i = true) {Rd Wr : Nat → Prop}
    {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64} {next : MachineData → Effects}
    (h : AllS Rd Wr Q (@Instr.interp L i s p next fun a s => .done ⟨s, a⟩)) {v : Int}
    (hv : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some v) :
    ∃ s', Q ⟨s', Int64.ofBitVec (BitVec.ofInt 64 v)⟩ := by
  unfold isRet at hr
  split at hr
  · have h : AllS Rd Wr Q (Kraken.require_access require_read_access (s.regs.get64 .rsp) 8 _) := h
    unfold Kraken.require_access at h
    have hv' : Mem.loadInt s.dmem (s.regs.get64 .rsp) Width.W64.bytes = some v := hv
    dsimp only at h
    split at h
    · have h := h.2
      rw [hv'] at h
      exact ⟨_, h⟩
    · have h := h.2.2
      rw [hv'] at h
      exact ⟨_, h⟩
  · cases hr

namespace Laid
variable {Λ : Layer f code ro} {rest : Program} [W : WellFormedLayout (Start.code ++ rest)] (P : Laid Λ rest)

omit W in
theorem sections_eq (Λ : Layer f code ro) : f.sections = [Λ.start.section f, Λ.text.section f] := by
  unfold File.sections
  rw [Λ.code_eq]
  rfl

omit W in
theorem apart_sections (Λ : Layer f code ro) : f.code.Pairwise fun g h => g.addr + g.filesz ≤ h.addr := by
  have order := Λ.order
  rw [Λ.code_eq]
  refine List.pairwise_cons.mpr ⟨fun g hg => ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton.mp hg]
  omega

omit W in
theorem fit_sections (Λ : Layer f code ro) : ∀ g ∈ f.code, g.addr + g.filesz < 2 ^ 64 := by
  have order := Λ.order
  rw [Λ.code_eq]
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> omega

omit W in
theorem fetch (Λ : Layer f code ro) {pc next : Int64} {d : Decoded} (h : Fetch f.sections pc d next) :
    f.fetch pc = some (d, next) := fetch_of_machine (apart_sections Λ) (fit_sections Λ) h

/-! ## A call of a routine -/

omit W in
/-- The decoder arrives at each routine from the front of the section. -/
theorem routine_boundary (Λ : Layer f code ro) (c : OsCall) : Boundary (Λ.start.section f) (Λ.os + osOffset c) := by
  have size : Λ.os + 49 = Λ.start.filesz :=
    (walk_data (L := Λ.labels) (ds := osPart) (by decide) Λ.os_holds).symm
  have size' : (Λ.start.section f).size = Λ.start.filesz := rfl
  have first : Boundary (Λ.start.section f) Λ.os :=
    boundary_of_walk .front start_dirs Λ.start_holds (by omega)
  have go : ∀ c c' : OsCall, c ≠ .exit → osOffset c' = osOffset c + 8 → osOffset c ≤ 32 →
      Boundary (Λ.start.section f) (Λ.os + osOffset c) → Boundary (Λ.start.section f) (Λ.os + osOffset c') := by
    intro c c' hc e le b
    have b := Boundary.next b (by omega) (Λ.os_mov c)
    have b := Boundary.next b (by omega) (Λ.os_syscall c)
    have b := Boundary.next (o := Λ.os + osOffset c + 7) b (by omega) (Λ.os_ret c hc)
    rw [e]
    exact b
  have b0 : Boundary (Λ.start.section f) (Λ.os + osOffset .openat) := first
  have b1 := go _ .read (by decide) rfl (by decide) b0
  have b2 := go _ .mmap (by decide) rfl (by decide) b1
  have b3 := go _ .madvise (by decide) rfl (by decide) b2
  have b4 := go _ .write (by decide) rfl (by decide) b3
  have b5 := go _ .exit (by decide) rfl (by decide) b4
  cases c <;> assumption

include P

/-- The three instructions of a routine, and where they are. -/
theorem routine_at (c : OsCall) : ∃ a1 a2, Fetch f.sections (@entry (host rest) c)
      (movEax (Int64.ofNat (Machine.sysNumber c))) a1 ∧
    Fetch f.sections a1 .syscall a2 ∧ StartsAt f (@entry (host rest) c) ∧ StartsAt f a1 ∧
    (c ≠ .exit → ∃ a3, Fetch f.sections a2 retq a3 ∧ StartsAt f a2) := by
  obtain ⟨K, arr, h1, -, -, off⟩ := P.routine c
  have size : Λ.os + 49 = Λ.start.filesz := P.startLe
  have size' : (Λ.start.section f).size = Λ.start.filesz := rfl
  have e : @entry (host rest) c = (Λ.start.section f).at (Λ.os + osOffset c) := by
    refine (label_at! h1).trans ?_
    rw [P.addr_eq, off]
    rfl
  have mem : Λ.start.section f ∈ f.sections := by rw [sections_eq Λ]; exact List.mem_cons_self
  have ho : osOffset c ≤ 40 := by cases c <;> decide
  have b := routine_boundary Λ c
  have b1 := Boundary.next b (by omega) (Λ.os_mov c)
  have b2 := Boundary.next b1 (by omega) (Λ.os_syscall c)
  rw [e]
  refine ⟨_, _, ⟨_, mem, Λ.os + osOffset c, 5, by omega, rfl, rfl, Λ.os_mov c⟩,
    ⟨_, mem, Λ.os + osOffset c + 5, 2, by omega, rfl, rfl, Λ.os_syscall c⟩, ⟨_, mem, _, b, by omega, rfl⟩,
    ⟨_, mem, _, b1, by omega, rfl⟩, fun hc => ?_⟩
  exact ⟨_, ⟨_, mem, Λ.os + osOffset c + 7, 1, by omega, rfl, rfl, Λ.os_ret c hc⟩, _, mem, _, b2, by omega, rfl⟩

section
variable {args : List (List UInt8)} {p0 : Proc} {post Extra : Proc → Prop} {d : MachineData} {input : Option Input}

/-- **A call of a routine is three steps of the bytes**: the number of the call goes to `eax`, then come `syscall` and
`ret`. `Extra` is what is shown of each state on the way besides `Safety`: `plain` shows it before the first
instruction, `call` before the `syscall`, and `leave` before the `ret`, which goes to the address of `q`. -/
theorem routine_steps {c : OsCall}
    (h : osCallS f.image (Own p0) (ArgByte args p0) (Readable f args p0) c ⟨⟨d, @entry (host rest) c⟩, input⟩ post)
    (plain : ∀ {p : Proc} {i : Decoded} {next : Int64}, StartsAt f p.m.pc → Fetch f.sections p.m.pc i next →
      i ≠ .syscall → (∀ z w, i ≠ .instr (.regular z w .ret)) → Extra p)
    (call : ∀ {a next : Int64} {v : UInt64}, StartsAt f a → Fetch f.sections a .syscall next →
      v.toNat = Machine.sysNumber c → Extra ⟨⟨{ d with regs := { d.regs with rax := v } }, a⟩, input⟩)
    (leave : ∀ {p q : Proc} {next : Int64}, StartsAt f p.m.pc → Fetch f.sections p.m.pc retq next →
      RetAddr p.m.data q.m.pc → post q → Extra p) :
    Eventually (fun p post => stepSafe f args p0 p post ∧ Extra p) post ⟨⟨d, @entry (host rest) c⟩, input⟩ := by
  obtain ⟨ht, hr, h⟩ := h
  have hne : c ≠ .exit := fun e => by subst e; exact h
  obtain ⟨a1, a2, hf1, hf2, s1, s2, more⟩ := P.routine_at c
  obtain ⟨a3, hf3, s3⟩ := more hne
  have toBytes := fun {p : Proc} {post : Proc → Prop} =>
    stepSafe_of_procStepS (apart_sections Λ) (fit_sections Λ) (args := args) (p0 := p0) (p := p) (post := post)
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (Machine.sysNumber c)).toBitVec.truncate 32).zeroExtend 64) } },
        a1⟩, input⟩)
    ⟨toBytes ⟨_, a1, hf1, Machine.run_movEaxS _ _ _ _ rfl⟩,
      plain s1 hf1 (fun e => nomatch e) fun _ _ e => nomatch e⟩ ?_
  rintro _ rfl
  refine .step _ (Eventually _ post) ⟨toBytes ⟨.syscall, a2, hf2, fun c' hc' => ?_, c, Machine.rax_number c, ?_⟩,
    call s2 hf2 (Machine.rax_number c)⟩ fun _ hq => hq
  · obtain rfl : c = c' := Machine.sysNumber_inj ((Machine.rax_number c).symm.trans hc')
    exact touch_rax _ ht
  refine Machine.kernel_mono (fun res mem f' hk rcx r11 fl z => ?_) (Machine.kernel_rax _ h)
  obtain ⟨ra, ⟨v, hv, hra⟩, hpost⟩ := hk
  refine .step _ (fun q => q = ⟨⟨back d res mem rcx r11 fl z, ra⟩, f'⟩)
    ⟨toBytes ⟨retq, a3, hf3, ?_⟩, leave s3 hf3 ⟨v, hv, hra⟩ (hpost rcx r11 fl z)⟩ ?_
  · show V2.AllP _ _ (fun _ => True) _ (run retq _ a3)
    exact Machine.run_retqS ⟨Machine.afterCall _ res mem rcx r11 fl z, a2⟩ a3 _ ra ⟨v, hv, hra⟩ hr rfl
  · rintro _ rfl
    exact .done _ (hpost rcx r11 fl z)

/-- **The call of `exit` is one step of the bytes**, which ends at the `syscall`. -/
theorem exit_step (plain : ∀ {p : Proc} {i : Decoded} {next : Int64}, StartsAt f p.m.pc →
      Fetch f.sections p.m.pc i next → i ≠ .syscall → (∀ z w, i ≠ .instr (.regular z w .ret)) → Extra p) :
    Eventually (fun p post => stepSafe f args p0 p post ∧ Extra p)
      (fun q => StartsAt f q.m.pc ∧ ∃ status, Exits f q status) ⟨⟨d, @entry (host rest) .exit⟩, input⟩ := by
  obtain ⟨a1, a2, hf1, hf2, s1, s2, -⟩ := P.routine_at .exit
  refine .step _ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rax := UInt64.ofBitVec (((Int64.ofNat (Machine.sysNumber .exit)).toBitVec.truncate 32).zeroExtend 64) } },
        a1⟩, input⟩)
    ⟨stepSafe_of_procStepS (apart_sections Λ) (fit_sections Λ) ⟨_, a1, hf1, Machine.run_movEaxS _ _ _ _ rfl⟩,
      plain s1 hf1 (fun e => nomatch e) fun _ _ e => nomatch e⟩ ?_
  rintro _ rfl
  exact .done _ ⟨s2, _, exits_of_machine (apart_sections Λ) (fit_sections Λ)
    ⟨⟨a2, hf2⟩, Machine.rax_number .exit, rfl⟩⟩

end

/-! ## `Along` at each step -/

omit W P in
/-- At an instruction that is no `ret` there is nothing to say of the stack. -/
theorem along_other (Λ : Layer f code ro) {p : Proc} {d : Decoded} {next : Int64} (start : StartsAt f p.m.pc)
    (h : Fetch f.sections p.m.pc d next) (no : ∀ z w, d ≠ .instr (.regular z w .ret)) : Along f p :=
  ⟨start, fun e => absurd (Prod.mk.inj (Option.some.inj ((fetch Λ h).symm.trans e))).1 (no _ _)⟩

/-- What is after a call of the program is after a call of the file. -/
theorem call_ends {v : Int64} (h : AfterCall (host rest) v) : CallEnds f v := by
  obtain ⟨k, i, hd, call, rfl⟩ := h
  have hd : (Start.code ++ rest)[k]? = some (.instr i) := hd
  obtain ⟨p, K, j, o, d, n, which, hK, rfl, hd', dec, res, le, start, a, b, -⟩ := P.instr hd
  obtain ⟨z, w, t, rfl⟩ := @resolve_call Λ.labels _ _ _ res call
  have fits := part_fits (Λ := Λ) (p := p) (by rcases which with rfl | rfl <;> simp [Layer.rest])
  refine ⟨p.s, ?_, o, n, z, w, t, start, ?_, dec, ?_⟩
  · rw [sections_eq Λ]
    rcases which with rfl | rfl <;> simp [Layer.pStart, Layer.pText]
  · rcases which with rfl | rfl
    · exact Nat.le_trans le Λ.os_le
    · exact le
  · show (Start.code ++ rest).toExecutable.addrOf (K + j + 1) = _
    rw [P.addr_eq, b]
    rfl

section
variable {args : List (List UInt8)} {p0 : Proc} {post : Proc → Prop}

/-- A routine returns to an address after a call. -/
theorem routine_run {c : OsCall} {d : MachineData} {input : Option Input}
    (h : osCallS f.image (Own p0) (ArgByte args p0) (Readable f args p0) c ⟨⟨d, @entry (host rest) c⟩, input⟩
      fun q => AfterCall (host rest) q.m.pc ∧ post q) :
    Eventually (stepAlong f args p0) post ⟨⟨d, @entry (host rest) c⟩, input⟩ := by
  refine eventually_trans _ _ _ _ (P.routine_steps h (fun start at_ _ no => along_other Λ start at_ no)
    (fun start at_ _ => along_other Λ start at_ fun _ _ e => nomatch e) fun start _ ra after => ⟨start, ?_⟩)
    fun q h => .done q h.2
  intro z w next _ v hv
  have after := after.1
  rw [retAddr_unique ra ⟨v, hv, rfl⟩] at after
  exact P.call_ends after

/-- **A step along the run of the program is one of the bytes, or a few.** -/
theorem step_bytes {p : Proc}
    (h : StepAlong (host rest) f.image (Own p0) (ArgByte args p0) (Readable f args p0) (Writable p0) p post) :
    Eventually (stepAlong f args p0) post p := by
  obtain ⟨⟨s, pc⟩, input⟩ := p
  rcases h with ⟨c, at_, -, call⟩ | ⟨k, i, hd, at_, now⟩
  · dsimp only at at_
    subst at_
    exact P.routine_run call
  · dsimp only at at_ now
    subst at_
    have hd : (Start.code ++ rest)[k]? = some (.instr i) := hd
    obtain ⟨p, K, j, o, d, n, which, hK, e, hd', dec, res, le, start, a, b, -⟩ := P.instr hd
    obtain ⟨dd, next, hf, same⟩ := P.placed.fetch hd
    have mem : p.s ∈ f.sections := by
      rw [sections_eq Λ]
      rcases which with rfl | rfl <;> simp [Layer.pStart, Layer.pText]
    have whole : o + n ≤ p.s.size := by
      rcases which with rfl | rfl
      · exact Nat.le_trans le Λ.os_le
      · exact le
    have pos := (decode_pos dec).1
    have here : (Start.code ++ rest).toExecutable.addrOf k = p.s.at o := by rw [P.addr_eq, a]; rfl
    have hf' : Fetch f.sections ((Start.code ++ rest).toExecutable.addrOf k) d (p.s.at (o + n)) :=
      ⟨p.s, mem, o, n, whole, here, rfl, dec⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((fetch Λ hf).symm.trans (fetch Λ hf')))
    have begins : StartsAt f ((Start.code ++ rest).toExecutable.addrOf k) := ⟨p.s, mem, o, start, by omega, here⟩
    refine .step _ _ ⟨?_, begins, ?_⟩ fun _ h => .done _ h
    · refine stepSafe_of_procStepS (apart_sections Λ) (fit_sections Λ) ⟨dd, _, hf, ?_⟩
      have now' : AllS (Readable f args p0) (Writable p0) (fun m => post ⟨m, input⟩)
          (Executable.step (Start.code ++ rest).toExecutable ⟨s, (Start.code ++ rest).toExecutable.addrOf k⟩
            .done) := by
        rw [step_at_instr hd]
        exact allS_mono (fun m h => h.2) _ now
      rw [same] at now'
      have now' := (allS_iff _).mp now'
      cases dd with
      | syscall => exact now'.elim
      | instr i => exact now'
      | jcc cc rel => exact now'
    · intro z w next' e v hv
      have e := (Prod.mk.inj (Option.some.inj ((fetch Λ hf).symm.trans e))).1
      subst e
      have ret := @resolve_ret Λ.labels _ _ _ _ res
      obtain ⟨s', h⟩ := returns_of_allS ret now hv
      exact P.call_ends (h.1 ret)

end

/-- **At every state of every run from the entry an instruction begins, and the return address of a `ret` is directly
after a call**: `Safety` with these two facts in it. The hypothesis is Doppio's theorem about the two calls of the
checker's text, in any program around it and in any layout. -/
theorem along {F : Kraken.Label → Bool} (R : Regular Λ F) {good : ByteArray → Prop}
    (h64 : System.Platform.numBits = 64) (h : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro)
    {args : List (List UInt8)} {p : Proc} (hp : Entry f args p) :
    Eventually (stepAlong f args p) (fun q => StartsAt f q.m.pc ∧ ∃ status, Exits f q status) p := by
  have run := P.runs R h64 h hp
  refine eventually_trans _ _ _ _ (run_of_steps P.step_bytes run) fun q hq => ?_
  obtain ⟨⟨d, pc⟩, input⟩ := q
  have at_ : pc = @entry (host rest) .exit := hq.1
  subst at_
  exact P.exit_step fun start at_ _ no => along_other Λ start at_ no

end Laid
end Agree.Along
