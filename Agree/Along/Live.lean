-- The proof of `step_cases` follows a passage of Doppio's (Doppio/Bytes/PlaceRun.lean), Apache License 2.0, changed.
module

public import Doppio.Safe.Step
public import Doppio.Binary.ProcessRun

/-!
# A state from which every run ends safely

`Live` says of a state of Doppio's process, as a Kraken program with some layout, that every checked run from it comes
to its end. Such a state is at an instruction of the program or at one of the six routines of the system calls
(`live_at`), and every state after its next step is live again (`live_instr`, `live_entry`).
-/

@[expose] public section
namespace Agree.Along
open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open ConLecheX86.Check ConLecheX86.Start
open ConLecheX86.Start.Safe (AllS stepS osCallS sysStepS touch)
open Doppio (BlockIn)
open Doppio.Bytes (isFill)

theorem allS_mono {Rd Wr : Nat → Prop} {P Q : MachineState → Prop} (h : ∀ m, P m → Q m) :
    ∀ e : Effects, AllS Rd Wr P e → AllS Rd Wr Q e := by
  intro e
  induction e with
  | done m => exact h m
  | undefined _ ih => exact fun a v => ih v (a v)
  | require_read_access _ _ ih | require_write_access _ _ ih => exact fun a => ⟨a.1, ih () a.2⟩
  | require_exec_access _ _ ih => exact ih ()
  | _ => exact id

/-- A state from which every run ends safely has all of what holds after the step in each of several views. -/
theorem allS_forall {Rd Wr : Nat → Prop} {ι : Sort _} {P : MachineState → Prop} {Q : ι → MachineState → Prop} :
    ∀ e : Effects, AllS Rd Wr P e → (∀ i, AllS Rd Wr (Q i) e) → AllS Rd Wr (fun m => P m ∧ ∀ i, Q i m) e := by
  intro e
  induction e with
  | done m => exact fun a b => ⟨a, b⟩
  | undefined _ ih => exact fun a b v => ih v (a v) fun i => b i v
  | require_read_access _ _ ih | require_write_access _ _ ih => exact fun a b => ⟨a.1, ih () a.2 fun i => (b i).2⟩
  | require_exec_access _ _ ih => exact ih ()
  | _ => exact fun a _ => a

/-! ## Places in a program -/

section
variable {prog : Program} [W : WellFormedLayout prog]

theorem before_succ {k : Nat} {d : Directive} (hd : prog[k]? = some d) :
    prog.toExecutable.sizeBefore (k + 1) = prog.toExecutable.sizeBefore k + W.size k := by
  refine Kraken.Executable.sizeBefore_succ (c := { directive := d, size := W.size k }) _ ?_
  rw [Layout.apply_getElem?, hd]
  rfl

theorem size_instr {k : Nat} {i : Instr} (hd : prog[k]? = some (.instr i)) : 0 < W.size k := by
  unfold Layout.size
  rw [hd]
  exact W.instrSize_pos k

theorem size_array {k : Nat} {arr : ByteArray} (hd : prog[k]? = some (.byteArray arr)) : W.size k = arr.size := by
  unfold Layout.size
  rw [hd]

theorem size_label {k : Nat} {l : Kraken.Label} (hd : prog[k]? = some (.label l)) : W.size k = 0 := by
  unfold Layout.size
  rw [hd]

/-- Two directives that take bytes are at two addresses. -/
theorem index_unique {j k : Nat} {d e : Directive} (hj : prog[j]? = some d) (hk : prog[k]? = some e)
    (pj : 0 < W.size j) (pk : 0 < W.size k) (h : prog.toExecutable.addrOf j = prog.toExecutable.addrOf k) :
    j = k := by
  have same := Kraken.Program.sizeBefore_eq_of_addrOf_eq prog h
  change prog.toExecutable.sizeBefore j = prog.toExecutable.sizeBefore k at same
  have a := before_succ hj
  have b := before_succ hk
  rcases Nat.lt_trichotomy j k with l | l | l
  · have := prog.toExecutable.sizeBefore_mono (show j + 1 ≤ k from l); omega
  · exact l
  · have := prog.toExecutable.sizeBefore_mono (show k + 1 ≤ j from l); omega

theorem nodup_index {α β : Type} {f : α → Option β} {b : β} : ∀ {l : List α}, (l.filterMap f).Nodup →
    ∀ {i j : Nat} {x y : α}, l[i]? = some x → l[j]? = some y → f x = some b → f y = some b → i = j
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | a :: l, h, i, j, x, y, hi, hj, hx, hy => by
    have tail : (l.filterMap f).Nodup := by
      rw [List.filterMap_cons] at h
      split at h
      · exact h
      · exact (List.nodup_cons.mp h).2
    have head {k : Nat} {z : α} (e : f a = some b) (hk : l[k]? = some z) (hz : f z = some b) : False := by
      rw [List.filterMap_cons, e] at h
      exact (List.nodup_cons.mp h).1 (List.mem_filterMap.mpr ⟨z, List.mem_of_getElem? hk, hz⟩)
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hi
        exact (head hx hj hy).elim
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hj
        exact (head hy hi hx).elim
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        rw [nodup_index tail hi hj hx hy]

/-- **A label is the address of its directive.** -/
theorem label_at {k : Nat} {l : Kraken.Label} (hd : prog[k]? = some (.label l)) :
    prog.toExecutable.labels.label? l = some (prog.toExecutable.addrOf k) := by
  have ex : ∃ x, x ∈ prog ∧ Kraken.Directive.isLabel l x = true :=
    ⟨_, List.mem_of_getElem? hd, by simp [Kraken.Directive.isLabel]⟩
  have found := List.findIdx?_eq_some_of_exists ex
  obtain ⟨lt, is, -⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have at_ : prog[prog.findIdx (·.isLabel l)]? = some (.label l) := by
    rw [List.getElem?_eq_getElem lt]
    exact congrArg some (Kraken.Directive.isLabel_iff.mp is)
  rw [Kraken.label?_eq_some_addrOf found]
  have : prog.findIdx (·.isLabel l) = k := by
    have u := W.unique_labels
    unfold Kraken.Program.labels at u
    exact nodup_index u at_ hd rfl rfl
  rw [this]

theorem label_at! {k : Nat} {l : Kraken.Label} (hd : prog[k]? = some (.label l)) :
    @Labels.label! prog.toExecutable.labels l = prog.toExecutable.addrOf k :=
  Kraken.Labels.label!_of_label? (label_at hd)

/-- The step of the program at an instruction. -/
theorem step_at_instr {k : Nat} {i : Instr} (hd : prog[k]? = some (.instr i)) (s : MachineData) :
    Executable.step prog.toExecutable ⟨s, prog.toExecutable.addrOf k⟩ .done =
      @Instr.interp prog.toExecutable.labels i s ⟨prog.toExecutable.addrOf k, prog.toExecutable.addrOf (k + 1)⟩
        (fun s => .done ⟨s, prog.toExecutable.addrOf (k + 1)⟩) (fun a s => .done ⟨s, a⟩) := by
  have pos := size_instr hd
  have next : prog.toExecutable.addrOf (k + 1) = prog.toExecutable.addrOf k + .ofNat (W.size k) :=
    prog.toExecutable.addrOf_succ (c := { directive := .instr i, size := W.size k })
      (by rw [Layout.apply_getElem?, hd]; rfl)
  unfold Executable.step
  dsimp only
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (Kraken.Program.directivesAtAddress_addrOf prog hd pos),
    next]
  rfl

/-- **Where the program is no instruction it has no step.** -/
theorem step_cases (noFill : ∀ (k : Nat) (d : Directive), prog[k]? = some d → isFill d = false) (s : MachineData)
    (pc : Int64) :
    (∃ k i, prog[k]? = some (.instr i) ∧ pc = prog.toExecutable.addrOf k) ∨
      Executable.step prog.toExecutable ⟨s, pc⟩ .done = .done ⟨s, pc⟩ ∨
      ∃ msg, Executable.step prog.toExecutable ⟨s, pc⟩ .done = .unimplemented msg := by
  by_cases hex : ∃ k d, prog[k]? = some d ∧ 0 < W.size k ∧ pc = prog.toExecutable.addrOf k
  · obtain ⟨k, d, hd, hz, rfl⟩ := hex
    cases d with
    | instr inst => exact .inl ⟨k, inst, hd, rfl⟩
    | label l => rw [size_label hd] at hz; exact absurd hz (Nat.lt_irrefl 0)
    | byteArray arr => exact .inr (.inr (Doppio.Bytes.step_data hd (size_array hd ▸ hz) s))
    | word n e =>
      refine .inr (.inr ?_)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        unfold Layout.size at hz
        rw [hd] at hz
        have hz' : 0 < n := hz
        exact ⟨n - 1, by omega⟩
      unfold Executable.step
      dsimp only
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
        (Kraken.Program.directivesAtAddress_addrOf prog hd hz)]
      simp only [Directives.interp, Directive.interp]
      exact ⟨_, rfl⟩
    | align _ _ => exact nomatch noFill k _ hd
    | nop _ => exact nomatch noFill k _ hd
    | nops _ => exact nomatch noFill k _ hd
  · refine .inr (.inl ?_)
    have none : Kraken.ZeroSizePrefix (prog.toExecutable.directivesAtAddress pc) [] := by
      refine ⟨prog.toExecutable.directivesAtAddress pc, by simp, fun c hc => ?_⟩
      obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress prog hc
      refine Classical.byContradiction fun hne => hex ⟨i, prog[i], List.getElem?_eq_getElem i.isLt, ?_, hi.symm⟩
      exact Nat.pos_of_ne_zero hne
    unfold Executable.step
    dsimp only
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix none]
    rfl

end

/-! ## Live states -/

/-- **The shape of the programs of this proof**: no filling directive, and each routine of the system calls is a label
and then a block of bytes. -/
structure Shape (H : Host) : Prop where
  noFill : ∀ (k : Nat) (d : Directive), H.prog[k]? = some d → isFill d = false
  routine : ∀ c : OsCall, ∃ K arr, H.prog[K]? = some (.label c.name) ∧ H.prog[K + 1]? = some (.byteArray arr) ∧
    0 < arr.size

section
variable {H : Host} (S : Shape H)
include S

/-- The address of a routine is that of its block of bytes. -/
theorem Shape.place (c : OsCall) : ∃ K arr, H.prog[K + 1]? = some (.byteArray arr) ∧ 0 < arr.size ∧
    H.prog[K]? = some (.label c.name) ∧
    entry c = H.prog.toExecutable.addrOf K ∧ entry c = H.prog.toExecutable.addrOf (K + 1) := by
  obtain ⟨K, arr, h1, h2, h3⟩ := S.routine c
  have e : entry c = H.prog.toExecutable.addrOf K := label_at! h1
  exact ⟨K, arr, h2, h3, h1, e, e.trans (Doppio.Bytes.addrOf_succ_label h1).symm⟩

theorem Shape.not_instr {c : OsCall} {k : Nat} {i : Instr} (hd : H.prog[k]? = some (.instr i)) :
    H.prog.toExecutable.addrOf k ≠ entry c := by
  intro e
  obtain ⟨K, arr, h2, h3, -, -, h⟩ := S.place c
  have := index_unique hd h2 (size_instr hd) (size_array h2 ▸ h3) (e.trans h)
  subst this
  rw [hd] at h2
  cases h2

theorem Shape.osEntries : @OsEntries H where
  distinct c c' h := by
    obtain ⟨K, arr, h2, h3, h1, -, e⟩ := S.place c
    obtain ⟨K', arr', h2', h3', h1', -, e'⟩ := S.place c'
    have : K + 1 = K' + 1 := index_unique h2 h2' (size_array h2 ▸ h3) (size_array h2' ▸ h3') (e.symm.trans (h.trans e'))
    obtain rfl : K = K' := by omega
    rw [h1] at h1'
    have name := Kraken.Directive.label.inj (Option.some.inj h1')
    cases c <;> cases c' <;> first | rfl | exact absurd name (by decide)
  noStep c d post := by
    obtain ⟨K, arr, h2, h3, -, -, e⟩ := S.place c
    obtain ⟨msg, step⟩ := Doppio.Bytes.step_data h2 h3 d
    intro h
    unfold _root_.Kraken.X64.step1 at h
    rw [e] at h
    change Kraken.Effects.All post (Executable.step H.prog.toExecutable _ .done) at h
    rw [step] at h
    exact h

end

section
variable [H : Host] (S : Shape H) (image Ow Ar Rd Wr : Nat → Prop) (isFile : ZeroMeans)

/-- **Every run from `p` ends safely.** -/
def Live (p : Proc) : Prop := Eventually (sysStepS image Ow Ar Rd Wr) (Ended isFile) p

variable {image Ow Ar Rd Wr isFile}
include S

/-- **A live state is at an instruction or at a routine.** -/
theorem live_at {p : Proc} (h : Live image Ow Ar Rd Wr isFile p) :
    (∃ k i, H.prog[k]? = some (.instr i) ∧ p.m.pc = H.prog.toExecutable.addrOf k) ∨ ∃ c, p.m.pc = entry c := by
  induction h with
  | done p h => exact .inr ⟨_, h.1⟩
  | step p mid now _ ih =>
    rcases now with ⟨c, h, -⟩ | ⟨-, h⟩
    · exact .inr ⟨c, h⟩
    · obtain ⟨⟨s, pc⟩, input⟩ := p
      rcases step_cases S.noFill s pc with h' | e | ⟨msg, e⟩
      · exact .inl h'
      · have h : AllS Rd Wr _ (Executable.step H.prog.toExecutable ⟨s, pc⟩ .done) := h
        rw [e] at h
        exact ih _ h
      · have h : AllS Rd Wr _ (Executable.step H.prog.toExecutable ⟨s, pc⟩ .done) := h
        rw [e] at h
        exact h.elim

/-- **After an instruction a live state is live.** -/
theorem live_instr {k : Nat} {i : Instr} (hd : H.prog[k]? = some (.instr i)) {s : MachineData} {input : Option Input}
    (h : Live image Ow Ar Rd Wr isFile ⟨⟨s, H.prog.toExecutable.addrOf k⟩, input⟩) :
    AllS Rd Wr (fun m => Live image Ow Ar Rd Wr isFile ⟨m, input⟩)
      (@Instr.interp H.prog.toExecutable.labels i s
        ⟨H.prog.toExecutable.addrOf k, H.prog.toExecutable.addrOf (k + 1)⟩
        (fun s => .done ⟨s, H.prog.toExecutable.addrOf (k + 1)⟩) (fun a s => .done ⟨s, a⟩)) := by
  cases h with
  | done _ h => exact absurd h.1 (S.not_instr hd)
  | step _ mid now later =>
    rcases now with ⟨c, h, -⟩ | ⟨-, h⟩
    · exact absurd h (S.not_instr hd)
    · have h : AllS Rd Wr _ (Executable.step H.prog.toExecutable ⟨s, _⟩ .done) := h
      rw [step_at_instr hd] at h
      exact allS_mono (fun m h => later _ h) _ h

/-- **After a system call a live state is live.** -/
theorem live_entry {c : OsCall} (hc : c ≠ .exit) {s : MachineData} {input : Option Input}
    (h : Live image Ow Ar Rd Wr isFile ⟨⟨s, entry c⟩, input⟩) :
    osCallS image Ow Ar Rd c ⟨⟨s, entry c⟩, input⟩ (Live image Ow Ar Rd Wr isFile) := by
  cases h with
  | done _ h => exact absurd (S.osEntries.distinct _ _ h.1) hc
  | step _ mid now later =>
    rcases now with ⟨c', h, -, a, b, k⟩ | ⟨h, -⟩
    · obtain rfl := S.osEntries.distinct _ _ h
      refine ⟨a, b, Doppio.Machine.kernel_mono (fun _ _ _ ⟨ra, r, h⟩ => ⟨ra, r, fun x y z w => later _ (h x y z w)⟩) k⟩
    · exact absurd rfl (h c)

end

end Agree.Along
