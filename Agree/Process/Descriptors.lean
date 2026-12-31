module

public import Agree.Process.KernelCalls

/-!
# The table of descriptors during an `openat`

Rattle's kernel notes in the table that a call is under way, and may give the new descriptor any number that is free.
This file has the table during the call (`begun`) and after it (`gained`), for a process with a single thread.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel)

section
variable {descriptors : List Nat} {input : Option Input} {t : FdTable} {x y : State} {i n : Nat}
  {file : FdInfo}

/-- The call of thread `i` that will return a new descriptor, with nothing else under way. -/
def openingCall (i : Nat) (slots : FdSlots) : FdCall := ⟨i, .returns, 1, 0, slots, .const 0⟩

/-- The table while that call is under way. -/
def begun (i : Nat) (t : FdTable) : FdTable := { t with calls := [openingCall i t.slots] }

/-- The table with a new file at the number `n`. -/
def gained (n : Nat) (file : FdInfo) (t : FdTable) : FdTable :=
  { FdTable.note (n, file) t with slots := t.slots.set n .live }

/-- The request puts the call in the table. -/
theorem begin_idle (idle : t.calls = []) : FdTable.begin i .returns 1 t = begun i t := by
  simp [FdTable.begin, idle, begun, openingCall, FdWork.firstSeen]

/-- The reply takes it out again. -/
theorem finish_begun (idle : t.calls = []) : FdTable.finish i (begun i t) = t := by
  cases t
  simp only at idle
  simp [FdTable.finish, begun, openingCall, idle]

/-- The new number was not live, and it is all that changes in the table. -/
theorem giveAll_begun (idle : t.calls = [] ∧ t.reused = []) (small : n < 2 ^ 31) :
    (FdTable.note (n, file) (begun i t)).giveAll i (2 ^ 31) [n] =
      if t.slots.get n = .live then none else some (gained n file t) := by
  obtain ⟨slots, calls, reused, files⟩ := t
  obtain ⟨rfl, rfl⟩ := idle
  have none' : n - 2 ^ 31 = 0 := by omega
  by_cases live : slots.get n = .live
  · simp [FdTable.giveAll, FdTable.give, FdTable.call, FdTable.note, begun, openingCall, passesOver, none',
      FdCall.lost, live, FdTable.mayBeClosed, FdTable.closers, FdCall.closes]
  · simp [FdTable.giveAll, FdTable.give, FdTable.call, FdTable.note, begun, openingCall, passesOver, none',
      FdCall.lost, live, FdTable.finish, FdTable.install, FdTable.touch, FdTable.changeAll, gained]

/-- **The reply to `openat`**: an error leaves the table as it was before the call, and a number must
be new and below 2 ^ 31. -/
theorem giveFds_begun (fds : x.fds = some (begun i t)) (idle : t.calls = [] ∧ t.reused = [])
    (loose : x.lowestFds = false ∧ x.fdLimit = none) :
    giveFds i 0 [] x = some { x with fds := some t } ∧
      giveFds i 0 [(n, file)] x = if n < 2 ^ 31 ∧ t.slots.get n ≠ .live then
        some { x with fds := some (gained n file t) } else none := by
  constructor
  · simp [giveFds, tryOnFds, fds, FdTable.giveAll, finish_begun idle.1]
  · by_cases small : n < 2 ^ 31
    · have given : FdTable.giveAll i 2147483648 [n] _ = _ :=
        giveAll_begun (i := i) (file := file) idle small
      have big : ¬ 2 ^ 31 ≤ n := by omega
      simp only [giveFds, tryOnFds, fds, loose.1, loose.2, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil]
      by_cases live : t.slots.get n = .live <;> simp [given, live, small, big]
    · have big : 2 ^ 31 ≤ n := by omega
      simp [giveFds, small, big]

/-- The file at the new number is the one that the call says, for nobody else was at the table. -/
theorem installed_begun (fds : x.fds = some (begun i t)) :
    x.installed i (some t) n file = (n, file) := by
  obtain ⟨info, access, mark⟩ := file
  cases mark <;> simp [State.installed, fds, FdTable.installed, FdTable.displaced, begun, openingCall,
    FdTable.call, FdCall.lost, FdCall.installsEarly]

/-- The table after a successful `openat`. -/
theorem Table.gained {fd : BitVec 64} {name : List UInt8} (h : Table descriptors none t)
    (small : fd.toNat < 2 ^ 31) (new : t.slots.get fd.toNat ≠ .live) (kind : file.kind = some .named)
    (access : file.access = some O_RDONLY) :
    Table descriptors (some ⟨name, fd, .empty, false⟩) (Agree.gained fd.toNat file t) := by
  have others : ∀ n, n = 1 ∨ n = 2 → n ≠ fd.toNat := fun n which e =>
    new (e ▸ (h.output n which).1)
  refine ⟨h.idle, nofun, fun n which => ?_, ?_⟩
  · have := h.output n which
    simpa [Agree.gained, FdTable.note, Table.get_set', others n which] using this
  · rintro _ ⟨⟩
    simp [Agree.gained, FdTable.note, Table.get_set', small, kind, access]

end

end Agree
