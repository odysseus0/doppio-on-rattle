import Agree
import Bsrl
open Agree

/-!
What `check.sh` prints: the statement as Lean reads it, the axioms of the main theorems, and the bytes that the theorem
is about, written to the file named as the argument.
-/

#check @doppio_on_linux
#print DoppioProved
#print Conditions
#print axioms doppio_on_linux
#print axioms doppio_accepts
#print axioms doppio_never_crashes
#print axioms conditions_exist
#print axioms reads
#print axioms bsr_differs_closed
#print axioms agrees_binary

def main (args : List String) : IO Unit := do
  let mut bytes := ByteArray.emptyWithCapacity doppioFile.size
  for i in [0:doppioFile.size] do
    bytes := bytes.push (UInt8.ofNat (doppioFile.get i).toNat)
  IO.FS.writeBinFile args.head! bytes
