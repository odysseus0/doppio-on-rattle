"""Writes Agree/Calls/Start.lean: Doppio's proof about its start code (deps/doppio/Doppio/Safe), for the stricter step
of Agree/Calls/Step.lean. A declaration is taken if it speaks of the step (`STEP`); the others stay Doppio's.
Each change is a replacement of text that must occur exactly as often as said here.

`STEP` names the step and what Doppio defines with it. `LENGTH` asks for a length above 0 because the length of a
`write` is a constant, or in r15, where each failure puts a constant. `INPUT` shows that the bytes `madvise` 4 names
are those of the input (`Area.mapped`), because the parser unmaps nothing."""

import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
source = root / "deps/doppio/Doppio/Safe"

STEP = re.compile(r"\b(sysStepS|Goes|Again|ArgsRead)\b")

HEAD = """\
-- Written by harness/gen_calls.py from Doppio/Safe/{Fail,Args,Setup,Calls,Whole}.lean of Doppio. Do not edit.
-- Copyright of the text: Doppio's authors, Apache License 2.0. Changed: the step is that of Agree/Calls/Step.lean, and
-- each system call shows what this step asks besides.
module

public import Agree.Calls.Step
import all Doppio.Start.Text
import Doppio.Safe.Tactic
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# Doppio's proof about its start code, with what two system calls need besides
-/

open Kraken.X64

@[expose] public section
namespace ConLecheX86.Start.Safe.Strict
open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap
open Doppio (BlockIn)
"""

WHY = "    (hmsg : BlockIn image d.regs.r14.toBitVec d.regs.r15.toNat) :\n"
LENGTH = "    (hmsg : BlockIn image d.regs.r14.toBitVec d.regs.r15.toNat) (some : 0 < d.regs.r15.toNat) :\n"
REASONS = ["no_map", "bad_number", "unknown", "no_file", "no_open", "no_read", "too_large", "parse_accept",
           "no_give_back", "bad_code"]
INPUT = """(fun _ x hx =>
          mem_storeInt ((hkept x).mpr (mem_storeInt (hr.mapped x (by
            rw [← ebx', ← e13', ← pageUp_whole hwhole]; exact hx)))))"""

CHANGES = {
    "Fail": [
        (WHY, LENGTH, 2),
        (".write _ _ _ ⟨Or.inr rfl, hmsg⟩", ".write _ _ _ some ⟨Or.inr rfl, hmsg⟩", 1),
        (".write _ _ _ ⟨Or.inr rfl, blockIn", ".write _ _ _ (Nat.succ_pos _) ⟨Or.inr rfl, blockIn", 2),
        (".write _ _ _ ⟨Or.inl rfl", ".write _ _ _ (Nat.succ_pos _) ⟨Or.inl rfl", 1),
        ("(slot_back hw) hmsg\n", "(slot_back hw) hmsg some\n", 1),
    ] + [(f"(blockIn_rip G.{r}))", f"(blockIn_rip G.{r}) (Nat.succ_pos _))", 1) for r in REASONS],
    "Args": [],
    "Setup": [
        (".openat _ _ _ ", ".openat _ _ _ trivial ", 1),
        (".read _ _ _ ", ".read _ _ _ trivial ", 1),
        (".mmap _ _ _ ", ".mmap _ _ _ trivial ", 2),
        (".madvise _ _ _ ", ".madvise _ _ _ (fun h => absurd (show 14#64 = 4#64 from h) (by decide)) ", 2),
    ],
    "Calls": [(".madvise _ _ _ ", ".madvise _ _ _ " + INPUT + " ", 1)],
    "Whole": [],
}


def part(name):
    text = (source / f"{name}.lean").read_text()
    paragraphs = text.split("\n\n")
    variables = [p for p in paragraphs if p.startswith("variable (rest")]
    assert len(variables) == 1
    taken = "\n\n".join(p for p in paragraphs if STEP.search(p))
    for old, new, times in CHANGES[name]:
        assert taken.count(old) == times, (name, old, taken.count(old))
        taken = taken.replace(old, new)
    return f"/-! ## {name} -/\n\nsection\n{variables[0]}\n\n{taken}\n\nend\n"


text = HEAD + "\n" + "\n".join(part(name) for name in CHANGES) + "\nend ConLecheX86.Start.Safe.Strict\n"
(root / "Agree/Calls/Start.lean").write_text(text)
