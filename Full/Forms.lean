import Agree.Along.Good
import Doppio.Bytes.Binary.Texts

/-!
# The form of the checker's text

`checker_forms`: the text of the checker (`checkerCode`, which `Doppio.binaryLayer` lays over the binary) has the form
that `Forms` asks. Nothing of Doppio's proof is needed, only the text as Lean reads it.

The text is the `++` of one constant for each function of the checker. `Forms` is split along it, so that Lean's
kernel decides one function at a time.

This file takes seconds and 2 GB. What it imports does not: `ConLecheX86Text.PinData_7dff9c53` declares the checker's
table of 551644 numbers and needs more than 14 GB. The table is no part of `checkerCode`, and the proof does not use
it.
-/

namespace Agree.Along
open Doppio.Bytes.Binary
open Kraken.X64

theorem forms_append {a b : Program} : Forms (a ++ b) ↔ Forms a ∧ Forms b := List.forall_mem_append

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The checker's text has the form that `Forms` asks. -/
theorem checker_forms : Forms checkerCode := by
  delta checkerCode ConLecheX86.Text.Version37.code
  simp only [List.append_eq, forms_append]
  repeat' apply And.intro
  all_goals exact List.all_eq_true.mp (by decide +kernel)

end Agree.Along
