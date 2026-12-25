import Agree.Final
import Agree.Along.Forms
import Doppio.Bytes.Binary.Layer
import Doppio.Headline
import ConLecheX86.Check.FinalTwoStepOwn

/-!
# The final theorems, with Doppio's own proof in place

`doppio_on_linux` and its companions take what Doppio proves of its binary as a hypothesis (`DoppioProved`). Here
Doppio's own theorems are put in its place: `sound`, `version37_two_step_own` and `binaryLayer`. What is left is that
Lean is a 64-bit program, as in Doppio's own statement.

This file needs the whole of Doppio's proof: more than 10,000 files. It is in a directory of its own, so that `Agree.lean`
does not import it. Build it with `lake build Agree.Along.Binary`.
-/

namespace Agree
open X86 X86.User X86.User.Linux
open Doppio.Bytes.Binary (checkerCode checkerRodata)

universe w

/-- What `Final.lean` asks of Doppio, proved. -/
theorem doppioProved (h64 : System.Platform.numBits = 64) : DoppioProved.{w} checkerCode checkerRodata where
  sound := ⟨_, Doppio.sound.{w} h64⟩
  twoStep := ConLecheX86.Check.Final.version37_two_step_own
  layer := ⟨Doppio.Bytes.Binary.binaryLayer, rfl⟩
  forms := Along.checker_forms
  sixtyFour := h64

variable {ω : Type} {h : Host} {launch : Launch} {W : World interface ω} {waits : Prop} {scope : Scope}

/-- **Doppio's guarantee on Rattle's model of Linux**, with nothing taken over from Doppio unproved. -/
theorem doppio_on_linux_proved (h64 : System.Platform.numBits = 64) (ready : Conditions h launch W waits)
    {s : Closed interface State ω} (start : Start h W doppioFile launch s) :
    Defined x86Isa h.config (kernel .any scope) W s ∧
    Partial x86Isa h.config (kernel .any scope) W s (fun _ => MayEnd.{w} launch) ∧
    (¬ waits → Total x86Isa h.config (kernel .any scope) W s fun _ => MayEnd.{w} launch) :=
  doppio_on_linux (doppioProved h64) ready start

end Agree

#print axioms Agree.doppio_on_linux_proved
