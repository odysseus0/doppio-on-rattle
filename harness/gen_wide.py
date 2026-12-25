"""Writes Agree/WideBinary.lean: the check that the binary shifts no register of 8 or 16 bits, stretch after stretch."""
rows = (line.rstrip("\n").split("\t") for line in open(".lake/instructions.tsv"))
instructions = [(int(address, 16) - 0x20000000, len(code.split())) for address, code in rows]
checker = [i for i in instructions if i[0] >= 0]
start = len(instructions) - len(checker)
SIZE = 2000
stretches = [checker[i:i + SIZE] for i in range(0, len(checker), SIZE)]


def join(names):
    if len(names) == 1:
        return names[0]
    half = len(names) // 2
    return f"({join(names[:half])}.append {join(names[half:])})"


theorems = "".join(
    f"theorem wide{i} : Wide text {part[0][0]} {sum(part[-1])} := .of_stretch binary_wf {len(part)} (by decide +kernel)\n"
    for i, part in enumerate(stretches))
open("Agree/WideBinary.lean", "w").write(f"""module

public import Agree.ConverseSweep
public import Doppio.Bytes.Binary.Data

/-!
# No shift of 8 or 16 bits in `checker/bin/doppio`

The kernel evaluates `wideShift` for each instruction of the two sections of code. Written by `harness/gen_wide.py`.
-/

@[expose] public section
namespace Agree.Decode
open Doppio.Bytes.Binary

/-- The start code and the system calls: {start} instructions. -/
theorem startText_wide : Wide startText 0 startText.size :=
  .of_stretch binary_wf {start} (by decide +kernel)

{theorems}
/-- The checker: {len(checker)} instructions. -/
theorem text_wide : Wide text 0 text.size :=
  {join([f"wide{i}" for i in range(len(stretches))])}

end Agree.Decode
""")
