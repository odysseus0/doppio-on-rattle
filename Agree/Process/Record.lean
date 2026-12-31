module

public import Agree.Process.Doppio

/-!
# The record of the input, read off the trace

The final theorem speaks of the bytes that `read` delivered. Rattle's model keeps a trace of all requests and replies,
and `handed` reads off it which file was opened and what its reads delivered. Doppio's process keeps such a record of
its own. `Recorded` says that the two agree, and the lemmas say what one more event does to that.
-/

@[expose] public section
namespace Agree
open X86 X86.User X86.User.Linux X86.Insn
open Kraken.X64 (MachineData StatusFlags)
open Doppio (Writable sysNumber kernelTouch noLabels)
open ConLecheX86.Start (Proc OsCall Input kernel)

/-- A file that was opened: the thread that asked, the name in its request, and the new descriptor. -/
structure Opening where
  thread : Nat
  name : List Byte
  fd : U64

/-- The file that an event opens, if the event is a reply to `openat` and no error. -/
def opening : Event interface → Option Opening
  | .reply thread (.syscall .openat args _) a =>
    if isErrno a.result then none
    else some ⟨thread, match args with | _ :: .input name :: _ => name | _ => [], a.result⟩
  | _ => none

/-- The bytes that an event delivers from the file `o`, if the event is a reply to `read`, by the same thread and on
the descriptor of `o`, and no error. The result says how many of the bytes in the reply count. -/
def delivered (o : Opening) : Event interface → Option (List Byte)
  | .reply thread (.syscall .read (.value fd :: _) _) a =>
    if thread = o.thread ∧ fd = o.fd ∧ isErrno a.result = false then
      some ((a.outputs.headD []).take a.result.toNat)
    else none
  | _ => none

/-- What the kernel has handed over of one file: the name in the request, the descriptor, the bytes, and whether the
last `read` gave none. -/
structure Handed where
  name : List Byte
  fd : U64
  bytes : List Byte
  ended : Bool

/-- **The one file that was opened, and what was read from it.** If exactly one `openat` succeeded, these are the
bytes that the replies to `read` on its descriptor delivered since then, in order. If none or more than one succeeded,
there is no record. The name is the one in the request, which shows at most the first 4096 bytes of a name
(`cutName`). -/
def handed (trace : List (Event interface)) : Option Handed :=
  match trace.filterMap opening with
  | [o] =>
    let parts := (trace.dropWhile fun e => (opening e).isNone).filterMap (delivered o)
    some ⟨o.name, o.fd, parts.flatten, parts.getLast?.any List.isEmpty⟩
  | _ => none

section
/- `handed` on small traces. `opens` is a reply to an `openat` of the name `[1]`, `gives` a reply to a `read`. -/
private abbrev opens (fd : U64) : Event interface :=
  .reply 0 (.syscall .openat [.value AT_FDCWD, .input [1#8], .value 0#64, .value 0#64] false) ⟨fd, [], none⟩
private abbrev gives (fd : U64) (bytes : List Byte) : Event interface :=
  .reply 0 (.syscall .read [.value fd, .output 9, .value 9#64] false) ⟨.ofNat 64 bytes.length, [bytes], none⟩

example : handed [opens (negErrno 2), gives 3 [7#8], opens 3, gives 3 [8#8], gives 4 [9#8], gives 3 [5#8, 6#8]] =
    some ⟨[1#8], 3, [8#8, 5#8, 6#8], false⟩ := by rfl
example : handed [opens 3, gives 3 [8#8], gives 3 []] = some ⟨[1#8], 3, [8#8], true⟩ := by rfl
example : handed [opens 3, gives 3 [8#8], opens 4] = none := by rfl
end

/-- A request shows at most the first 4096 bytes of a name (`PATH_MAX`). -/
def cutName (name : List UInt8) : List Byte := (name.take PATH_MAX).map (·.toBitVec)

/-- Doppio's record of the input, as the trace shows it: the name is cut. -/
def shown (i : Input) : Handed := ⟨cutName i.name, i.fd, i.bytes.data.toList.map (·.toBitVec), i.ended⟩

/-- **The trace gives Doppio's record of the input**: no `openat` has succeeded, or one has, by this thread. -/
def Recorded (thread : Nat) : Option Input → List (Event interface) → Prop
  | none, trace => trace.filterMap opening = []
  | some i, trace => trace.filterMap opening = [⟨thread, cutName i.name, i.fd⟩] ∧ handed trace = some (shown i)

section
variable {trace : List (Event interface)} {e : Event interface} {thread : Nat} {input : Option Input}

theorem delivered_opening {o o' : Opening} (h : opening e = some o') : delivered o e = none := by
  unfold opening at h
  split at h
  · rfl
  · cases h

/-- The first file. -/
theorem Recorded.opens (h : Recorded thread none trace) {name : List UInt8} {fd : U64}
    (file : opening e = some ⟨thread, cutName name, fd⟩) :
    Recorded thread (some ⟨name, fd, .empty, false⟩) (trace ++ [e]) := by
  have h : trace.filterMap opening = [] := h
  have one : (trace ++ [e]).filterMap opening = [⟨thread, cutName name, fd⟩] := by
    simp [List.filterMap_append, h, file]
  have before : ∀ x ∈ trace, (opening x).isNone = true := fun x member =>
    Option.isNone_iff_eq_none.2 (List.filterMap_eq_nil_iff.1 h x member)
  refine ⟨one, ?_⟩
  rw [handed, one]
  simp only [List.dropWhile_append_of_pos before]
  simp [file, delivered_opening file, shown]

/-- What an event that opens no file adds to the bytes. -/
theorem handed_next {o : Opening} (one : trace.filterMap opening = [o]) (other : opening e = none) :
    handed (trace ++ [e]) = (handed trace).map fun h => match delivered o e with
      | none => h
      | some got => { h with bytes := h.bytes ++ got, ended := got.isEmpty } := by
  have still : (trace ++ [e]).filterMap opening = [o] := by simp [List.filterMap_append, one, other]
  have there : (trace.dropWhile fun e => (opening e).isNone).isEmpty = false := by
    refine Bool.eq_false_iff.2 fun none => ?_
    have whole := List.takeWhile_append_dropWhile (p := fun e => (opening e).isNone) (l := trace)
    rw [List.isEmpty_iff.1 none, List.append_nil] at whole
    have all := List.all_eq_true.1 (whole ▸ List.all_takeWhile (p := fun e => (opening e).isNone) (l := trace))
    have : trace.filterMap opening = [] :=
      List.filterMap_eq_nil_iff.2 fun x member => Option.isNone_iff_eq_none.1 (all x member)
    exact absurd (one.symm.trans this) nofun
  simp only [handed, still, one, List.dropWhile_append, there, List.filterMap_append, Option.map_some,
    Bool.false_eq_true, ite_false]
  cases given : delivered o e <;> simp [given]

/-- A `read` of the file. -/
theorem Recorded.reads {i : Input} (h : Recorded thread (some i) trace) (opens : opening e = none) {got : List Byte}
    (gives : delivered ⟨thread, cutName i.name, i.fd⟩ e = some got) :
    (trace ++ [e]).filterMap opening = [⟨thread, cutName i.name, i.fd⟩] ∧
      handed (trace ++ [e]) = some { shown i with bytes := (shown i).bytes ++ got, ended := got.isEmpty } := by
  refine ⟨by simp [List.filterMap_append, h.1, opens], ?_⟩
  rw [handed_next h.1 opens, h.2, gives]
  rfl

/-- Any other event changes nothing. -/
theorem Recorded.quiet (h : Recorded thread input trace) (opens : opening e = none)
    (gives : ∀ o, delivered o e = none) : Recorded thread input (trace ++ [e]) := by
  cases input with
  | none => exact (List.filterMap_append ..).trans (by rw [h]; simp [opens])
  | some i =>
    refine ⟨by simp [List.filterMap_append, h.1, opens], ?_⟩
    rw [handed_next h.1 opens, h.2, gives]
    rfl
end

end Agree
