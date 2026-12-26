"""Writes Agree/SweepText0.lean and so on, and Agree/SweepBinary.lean: the sweep of the two code sections, stretch after
stretch, from the list of instructions in .lake/instructions.tsv. Untrusted: a wrong cut makes the kernel's check fail."""

TEXT = 0x20000000      # The address of the section `.hand.text`.
PER_STRETCH = 400      # Instructions in one evaluation by the kernel.
PER_FILE = 40          # Stretches in one file.

starts = []
for line in open(".lake/instructions.tsv"):
    address, data = line.rstrip("\n").split("\t")
    if int(address, 16) >= TEXT:
        starts.append(int(address, 16) - TEXT)
        end = starts[-1] + len(data.split())

cuts = starts[::PER_STRETCH] + [end]
stretches = list(zip(cuts, cuts[1:]))
files = [stretches[i:i + PER_FILE] for i in range(0, len(stretches), PER_FILE)]


def join(proofs):
    """One proof that appends all the walks."""
    if len(proofs) == 1:
        return proofs[0]
    middle = len(proofs) // 2
    return f"({join(proofs[:middle])}.append {join(proofs[middle:])})"


for number, part in enumerate(files):
    walks = "\n".join(
        f"theorem walk{j} : Walk text {o} {e} := .of_stretch table_agree binary_wf (by decide +kernel)"
        for j, (o, e) in enumerate(part))
    with open(f"Agree/SweepText{number}.lean", "w") as out:
        out.write(f"""\
module

public import Agree.DecodeTable
public import Agree.Sweep
public import Doppio.Bytes.Binary.Data

/-!
The sweep of the section `.hand.text` from the offset {part[0][0]} to {part[-1][1]}. Written by `harness/gen_sweep.py`.
-/

@[expose] public section
namespace Agree.Decode.Text{number}
open Doppio.Bytes.Binary

{walks}

theorem walk : Walk text {part[0][0]} {part[-1][1]} :=
  {join([f"walk{j}" for j in range(len(part))])}

end Agree.Decode.Text{number}
""")

imports = "\n".join(f"public import Agree.SweepText{number}" for number in range(len(files)))
with open("Agree/SweepBinary.lean", "w") as out:
    out.write(f"""\
module

{imports}

/-!
The sweep of both code sections of `checker/bin/doppio`. Written by `harness/gen_sweep.py`.
-/

@[expose] public section
namespace Agree.Decode
open Doppio.Bytes.Binary

/-- The start code and the system calls. -/
theorem startText_walk : Walk startText 0 startText.size := .of_stretch table_agree binary_wf (by decide +kernel)

/-- The checker: {len(starts)} instructions. -/
theorem text_walk : Walk text 0 text.size :=
  {join([f"Text{number}.walk" for number in range(len(files))])}

end Agree.Decode
""")
print(len(files), "files,", len(stretches), "stretches")
