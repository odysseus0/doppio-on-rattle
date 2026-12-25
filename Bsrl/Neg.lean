import Bsrl.Main
/-! Controls: the check refuses the bitmap when it also lets control arrive at the first `je` of guard 1. -/
open Bsrl Doppio.Bytes.Binary
example : part text (starts1 ||| (1 <<< 0x1fa30)) 126 127 = false := by decide +kernel
example : part text (starts1 ||| (1 <<< 0x1fa30)) 127036 131134 = false := by decide +kernel
-- A bit inside an instruction (the second byte of the `bsrl`) is refused as well.
example : part text (starts1 ||| (1 <<< 0x1fa41)) 127036 131134 = false := by decide +kernel
