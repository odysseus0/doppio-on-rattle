#!/usr/bin/env python3
"""Writes Data.lean: the bitmap of instruction starts that Sweep.lean checks.
Input: `objdump -d checker/bin/doppio` on stdin. Untrusted: a wrong bitmap makes the Lean check fail."""
import re, sys
rows = {}
for l in sys.stdin:
    m = re.match(r'\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.*)', l)
    if m: rows[int(m[1], 16)] = m[3]
WIN = [(0x2001fa2a, 0x2001fa40), (0x2001faa4, 0x2001faba), (0x2001fbb2, 0x2001fbc8), (0x2001fc2c, 0x2001fc3a)]
def g(lo, hi):
    n = 0
    for a in rows:
        if lo <= a < hi and not any(x <= a <= y for x, y in WIN): n |= 1 << (a - lo)
    return n
S0, S1 = (0x401000, 890), (0x20000000, 252718)
starts = sorted(a - S1[0] for a in rows if S1[0] <= a) + [S1[1]]
cuts = [0]
for a in starts:
    if a - cuts[-1] >= 4096 or (a == S1[1] and a != cuts[-1]): cuts.append(a)
print("module\n\n@[expose] public section\n\nnamespace Bsrl\n")
print("/-- Bit `o`: an instruction starts at `0x401000 + o`. -/\ndef starts0 : Nat := 0x%x\n" % g(S0[0], S0[0] + S0[1]))
print("/-- Bit `o`: an instruction starts at `0x20000000 + o`, and it is none of the 24 of the four guards. -/\ndef starts1 : Nat := 0x%x\n" % g(S1[0], S1[0] + S1[1]))
print("/-- Where the sweep of `.hand.text` is cut into parts. -/\ndef cuts : List Nat := %s\n" % cuts)
print("end Bsrl")
