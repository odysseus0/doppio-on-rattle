#!/usr/bin/env python3
"""Writes Parts.lean from the cuts in Data.lean (the first argument) to stdout."""
import re, sys
c = [int(x) for x in re.search(r'cuts : List Nat := \[(.*)\]', open(sys.argv[1]).read())[1].split(',')]
print('''module

public import Bsrl.Check

/-! The sweep of the two executable sections, part by part, evaluated by Lean's kernel. Written by `gen_parts.py`. -/

open Bsrl Doppio.Bytes.Binary

@[expose] public section
namespace Bsrl

theorem start_part : part startText starts0 0 890 = true := by decide +kernel''')
for a, b in zip(c, c[1:]): print(f"theorem part_{a} : part text starts1 {a} {b} = true := by decide +kernel")
print('''
theorem parts : ∀ g ∈ cuts.zip cuts.tail, part text starts1 g.1 g.2 = true := by
  intro g hg
  simp only [cuts, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ''' + " | ".join(["rfl"] * (len(c) - 1)))
for a in c[:-1]: print(f"  · exact part_{a}")
print("\nend Bsrl")
