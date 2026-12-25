import Agree.AlongSide
import Doppio.Bytes.Binary.Layer
import ConLecheX86.Check.FinalTwoStepOwn

/-!
# `safe` for Doppio's binary, from Doppio's own proof

`binary_safe` for the layer that Doppio builds for its binary (`binaryLayer`) and the theorem that Doppio proves of the
checker's text (`version37_two_step_own`). `Doppio/Headline/Safe.lean` derives `Safety` from the same two.

This file needs the whole of Doppio's proof, which takes long to build. It is in a directory of its own, so that
`Agree.lean` does not import it.
-/

namespace Agree.Along
open Doppio Doppio.Bytes Doppio.Bytes.Binary
open ConLecheX86.Start (Proc)

set_option maxRecDepth 1000000 in
/-- The checker's text has the form that `Forms` asks. -/
theorem checker_forms : Forms checkerCode := List.all_eq_true.mp (by decide +kernel)

/-- **The hypothesis `safe` of `doppio_carried`, proved.** `Safety` has the same hypothesis on the platform. -/
theorem doppio_safe (h64 : System.Platform.numBits = 64) {args : List (List UInt8)} {p0 : Proc}
    (hp : Entry binary args p0) :
    Eventually (doppio binary args p0 side).step
      (fun q => side.starts q.m.pc ∧ ∃ status, Exits binary q status) p0 :=
  binary_safe binaryLayer rfl checker_forms h64 ConLecheX86.Check.Final.version37_two_step_own hp

end Agree.Along
