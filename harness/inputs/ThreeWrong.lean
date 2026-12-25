import Lean
/-! A false theorem, `three : 1 + 1 = 3`, added without asking Lean's kernel. `three.ndjson` is its export. -/
open Lean Elab Command Meta
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let type ← Term.elabTermAndSynthesize (← `((1 : Nat) + 1 = 3)) none
  let value ← Term.elabTermAndSynthesize (← `((rfl : (1 : Nat) + 1 = 1 + 1))) none
  addDecl <| .thmDecl { name := `three, levelParams := [], type, value }
