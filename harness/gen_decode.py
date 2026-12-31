"""Writes Agree/Decode/Strings00.lean and so on, one kernel check for each different instruction of the binary, and
Agree/Decode/Table.lean, the search tree of them all, from the list of instructions in .lake/instructions.tsv.
Untrusted: a wrong line makes the kernel's check fail.

An instruction is stored as one number, its key: its bytes, the first one lowest, and above them its length."""

LENGTH_SHIFT = 120
KEYS_PER_CHECK = 50
KEYS_PER_FILE = 1000


def key(data):
    return int.from_bytes(data, "little") + (len(data) << LENGTH_SHIFT)


def join(parts):
    """One balanced search tree from triples of the least key, the tree and the proof, all but the key as Lean text."""
    if len(parts) == 1:
        return parts[0]
    middle = len(parts) // 2
    least, left, left_proof = join(parts[:middle])
    split, right, right_proof = join(parts[middle:])
    return least, f"(.node {split:#x}\n {left} {right})", f"⟨{left_proof}, {right_proof}⟩"


with open(".lake/instructions.tsv") as rows:
    keys = sorted({key(bytes.fromhex(row.split("\t")[1])) for row in rows})

files = [keys[i:i + KEYS_PER_FILE] for i in range(0, len(keys), KEYS_PER_FILE)]
parts = []
for number, part in enumerate(files):
    checks, leaves = [], []
    for j, start in enumerate(range(0, len(part), KEYS_PER_CHECK)):
        group = part[start:start + KEYS_PER_CHECK]
        listed = ",\n  ".join(map(hex, group))
        checks.append(f"""\
def keys{j} : List Nat := [
  {listed}]
theorem agree{j} : ∀ k ∈ keys{j}, Agrees (unkey k) :=
  Each.of fun _ _ => ⟨by kernel_each, by kernel_each⟩
""")
        leaves.append((group[0], f"(.leaf keys{j})", f"agree{j}"))
    _, tree, proof = join(leaves)
    name = f"Strings{number:02d}"
    body = "\n".join(checks)
    with open(f"Agree/Decode/{name}.lean", "w") as out:
        out.write(f"""\
module

public import Agree.Decode.Tree

/-!
Instructions of `checker/bin/doppio`, part {number}: {len(part)} of the {len(keys)} different strings of bytes. Lean's kernel
checks by evaluation that Rattle's decoder reads from each what Doppio's decoder reads.
Written by `harness/gen_decode.py`.
-/

@[expose] public section
namespace Agree.Decode.{name}

{body}
def tree : Tree := {tree}

theorem agree : tree.All fun k => Agrees (unkey k) :=
  {proof}

end Agree.Decode.{name}
""")
    parts.append((part[0], f"{name}.tree", f"{name}.agree"))

_, tree, proof = join(parts)
imports = "\n".join(f"public import Agree.Decode.Strings{number:02d}" for number in range(len(files)))
with open("Agree/Decode/Table.lean", "w") as out:
    out.write(f"""\
module

{imports}

/-!
All {len(keys)} different instructions of `checker/bin/doppio`. Written by `harness/gen_decode.py`.
-/

@[expose] public section
namespace Agree.Decode

def table : Tree := {tree}

theorem table_agree : table.All fun k => Agrees (unkey k) :=
  {proof}

end Agree.Decode
""")
print(len(keys), "different instructions,", len(files), "files")
