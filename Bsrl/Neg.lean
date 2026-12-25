import Bsrl.Main
/-!
Controls: the check refuses the bitmap when it also lets control arrive at the first `je` of guard 1 (`0x1fa30`), and
when it has a bit inside an instruction (the second byte of the `bsrl`, `0x1fa41`).
-/
open Bsrl Doppio.Bytes.Binary
example : part text (startsLow ||| (1 <<< 0x1fa30)) 0 126 127 = false := by decide +kernel
example : part text (startsHigh ||| (1 <<< (0x1fa30 - middle))) middle 127036 131134 = false := by decide +kernel
example : part text (startsHigh ||| (1 <<< (0x1fa41 - middle))) middle 127036 131134 = false := by decide +kernel
