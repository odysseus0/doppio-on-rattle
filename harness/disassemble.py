"""Looks at Doppio's binary with `objdump`, without Lean: counts the instructions, finds the 32-bit `bsr`, and checks that
each is the last of six instructions that begin with `and` and `je` on its source, and that no jump, call or return
address is inside these six. An indirect jump or call would be reported. Needs binutils for x86-64."""

import pathlib
import re
import subprocess
import sys

GUARD = ["and", "je", "test", "je", "bswap", "bsr"]

root = pathlib.Path(__file__).resolve().parent.parent
binary = sys.argv[1] if len(sys.argv) > 1 else root / "deps/doppio/checker/bin/doppio"
listing = subprocess.run(["objdump", "-d", "--no-show-raw-insn", binary], check=True, capture_output=True, text=True).stdout
rows = [(int(a, 16), text.strip()) for a, text in re.findall(r"^\s*([0-9a-f]+):\t(.*)$", listing, re.M)]

scans = [i for i, (_, text) in enumerate(rows) if re.match(r"bsr\s.*%e", text)]
inside = {address for i in scans for address, _ in rows[i - len(GUARD) + 2:i + 1]}
guarded = all([text.split()[0] for _, text in rows[i - len(GUARD) + 1:i + 1]] == GUARD for i in scans)

arrivals, indirect = set(), 0
for (_, text), (following, _) in zip(rows, rows[1:]):
    if not re.match(r"j|call", text):
        continue
    target = re.match(r"\w+\s+([0-9a-f]+)\b", text)
    indirect += target is None
    if target:
        arrivals.add(int(target[1], 16))
    if text.startswith("call"):
        arrivals.add(following)

print(f"{len(rows)} instructions, {len(scans)} 32-bit bsr, each behind its guard: {guarded}")
print(f"{indirect} indirect jumps or calls, {len(arrivals & inside)} jump, call or return addresses inside a guard")
sys.exit(0 if guarded and not indirect and not arrivals & inside else 1)
