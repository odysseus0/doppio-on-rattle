# What holds along every run, and how to show it

Doppio's theorem `Safety` says of each step only that it is a step of the decoded instruction. The two models agree under three
conditions more (`Good` in `Agree/Along.lean`): an instruction of the binary begins at the program counter, a `ret` finds an
address directly after a call, and a 32-bit `bsr` does not find zero. No theorem of Doppio's states them. This page says where
they come from.

## Returns: the same run in many layouts

In Kraken's model a program is text, and the lengths of its instructions are left open. So Doppio's theorem about the text
(`Strong.TwoStepStatementOf`) is about **every** layout: any lengths. In each of them every run ends, and none gets stuck. That is
much more than is needed for the one layout of the binary, and it is what makes this argument possible.

Suppose that a `ret` could go to 0x47, and that the instruction before 0x47 is not a call. Take a second layout, in which that
instruction is one byte longer and the next is one byte shorter:

| Address | In the binary | In the copy |
|---|---|---|
| 0x44 | `add`, 3 bytes | `add`, 4 bytes |
| 0x47 | `mov`, 3 bytes | nothing begins here |
| 0x48 | | `mov`, 2 bytes |
| 0x4a | the next instruction | the next instruction |

Run both from the same state. Each instruction does the same in both, since it depends on its place only through the addresses
that it names, and those have moved along (`moves`). A `call` pushes the same address in both, because the copy moves no address
after a call. So registers and memory stay equal, and in the copy the `ret` goes to 0x47, too. Nothing begins there, so the
copy is stuck. But Doppio's theorem says that no run in any layout gets stuck. So no `ret` goes to 0x47.

There is one copy for each address to be excluded, and together they are a `Family`. `Family.runs` is the argument above. The rest
is the proof that the copies exist: an instruction of one byte cannot get shorter, so it moves as a whole with those behind it,
up to the first longer one (`Laid.long`).

That control is always where an instruction begins follows: a step goes on to the next instruction, to a label, or by a `ret`
to an address after a call.

| Read in this order | For |
|---|---|
| `Agree/AlongRuns` | `Family`, and the argument (`Family.runs`) |
| `Agree/AlongPlace`, `AlongMoves` | an instruction does the same at two addresses |
| `Agree/AlongLive` | `Live`: every run from here ends. Such a state is at an instruction or a routine |
| `Agree/AlongLayout` | the program with chosen offsets moved up by one byte |
| `Agree/AlongTwin`, `AlongFamily` | the layout of the binary (`Laid`), and a copy for each address (`Laid.family`) |
| `Agree/AlongHome`, `AlongCopies` | Doppio's theorem holds in the binary's layout and in each copy; so `Laid.runs` |
| `Agree/AlongBytes` | from Kraken's program back to the bytes of the file (`along`) |
| `Agree/Along`, `AlongSide` | the three conditions for Doppio's binary (`binary_along`, `binary_safe`) |

## `bsr`: a local invariant

The binary has four `bsrl`. Each is the last of six instructions that begin with `andl` and `je`, and this `je` leaves if the
source of the `bsrl` is zero (`Bsrl/Guard.lean`). So it is enough that control comes to a `bsrl` only through its guard. `Inv` in
`Bsrl/Main.lean` says that control is at an address where it may arrive from outside, or inside a guard, with the register as
the guard has left it. `inv_step` says that a step keeps this. It asks two things. No other instruction leads into a guard but
at its first: Lean's kernel checks this for every instruction of the binary (`leads`), in the same walk as the rest
(`Agree/Sweep.lean`). And no `ret` does: it goes to an address after a call, and none of these is inside a guard
(`CallEnds.arrive`).

## Two facts about the system calls

Each `write` has at least one byte, and each `madvise` with advice 4 names mapped bytes (`CallFacts`). Doppio's proof about its
start code knows both, but its theorem does not say so. So the step is made stricter (`Careful` in `Agree/CallsStep.lean`), and
Doppio's own proof text is run again for that step: `harness/gen_calls.py` writes `Agree/CallsStart.lean`. `Agree/CallsRun.lean`
carries the result to the bytes, and `Agree/Calls.lean` states it (`binary_safe_facts`).
