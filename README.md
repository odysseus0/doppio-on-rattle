# Doppio's guarantee also holds in Rattle's x86 model

[![Check](https://github.com/odysseus0/doppio-on-rattle/actions/workflows/check.yml/badge.svg)](https://github.com/odysseus0/doppio-on-rattle/actions/workflows/check.yml)

[Doppio](https://github.com/leanprover/doppio) is a Lean proof checker written in x86-64 assembly, with a Lean proof about its
machine code. The proof says that when Doppio accepts a file (exit status 0), [con-leche](https://github.com/leanprover/con-leche)
accepts it too, and the declarations in it have a model, so none of them proves `False`. (con-leche is a checker written in Lean
and itself proved sound.)

Such a proof is only as good as its model of the processor, the definition of what each instruction may do. Doppio's is
[Kraken](https://github.com/AeneasVerif/kraken). [Rattle](https://github.com/anthropics/rattle) has another one, written by other
people and tested on real processors. This repository proves in Lean that the two fit together on Doppio's released binary:

> **On every instruction of the binary, Kraken allows whatever Rattle allows, in every state that a run of Doppio reaches. So
> Doppio's guarantee also holds in Rattle's model of the processor and of Linux.**

Doppio's authors list this comparison among their [next steps](https://leanprover.github.io/doppio): "do both models allow the
same outcomes for each instruction Doppio uses?"

New to this? [What the theorem says](docs/walkthrough.md) explains it from four instructions of Doppio, in 15 minutes.

## Results

| Question | Answer | Theorem |
|---|---|---|
| Does Kraken allow every outcome that Rattle allows? | Yes, on all 62,626 instructions, and both decoders read the bytes the same way. `syscall`, which Kraken does not model, is compared with Doppio's own description of Linux | `reads`, `binary_safe_facts` |
| Is there an exception? | One, which Doppio never meets: 32-bit `bsr` with a zero source, on some Intel processors | `bsr_differs_closed`, `binary_safe_facts` |
| Does Rattle allow every outcome that Kraken allows? | Not always. Kraken is looser where an instruction leaves flags undefined, and on a `ret` to an address of 2^47 or above | `agrees_binary`, and the table in [`Converse/All.lean`](Agree/Converse/All.lean) |
| What follows for Doppio? | Start the binary with Rattle's `execve`, in [an ordinary launch](#what-it-rests-on). If the process exits with status 0, the bytes it read from the file are declarations that con-leche accepts and that have a model. It never ends by a crash such as SIGSEGV or SIGILL | `doppio_on_linux` |

The first row is the direction that Doppio's guarantee needs. Doppio's proof covers every outcome that Kraken allows, so it covers
every outcome that Rattle allows, too.

**The exception.** When the source of `bsr` is zero, Kraken keeps the destination register, as Intel's machine-readable manual
does. A footnote in the printed manual says that some older processors clear the upper half, and Rattle allows both. None of the
chips that Rattle has measured clears it. Doppio has four such instructions, and the proof shows that none of them ever sees a zero.

## Check it

    bash check.sh

The script downloads Doppio and Rattle at [fixed commits](docs/checks.md#versions), has Lean's kernel check every proof, and prints
the final statement with its assumptions and axioms. It also compares the bytes in the theorem with Doppio's released binary. It
needs `git`, `patch`, `python3` and [elan](https://github.com/leanprover/elan), and takes about 5 minutes on an M4 Max and 11 on a
Linux machine with 4 cores and 15 GB of memory.

What a reader has to judge is the statement: `Conditions`, `MayEnd` and `doppio_on_linux` in
[`Agree/Final.lean`](Agree/Final.lean), about 60 lines. Doppio and con-leche have accepted these proofs as well, and
[What was checked](docs/checks.md) has every run.

## What it rests on

- **Doppio's own theorems.** `check.sh` takes them as a hypothesis (`DoppioProved`), because their proof is more than 10,000
  files. `lake build Full` puts that proof in the place of the hypothesis (`doppio_on_linux_proved`), and then neither Kraken nor
  Doppio's description of Linux is left in the statement. This takes about 50 minutes and 29 GB of memory.
- **Rattle's model**, which has to match real processors and Linux. Its authors test this; it cannot be proved.
- **An ordinary launch that nothing interferes with** (`Conditions`). Standard output and error are open, a seccomp filter lets
  Doppio's six system calls pass, the 8 bytes below the first stack pointer are mapped, memory does not run out, and there is no
  `kill`, Ctrl-C or debugger. Nothing is assumed about the bytes that `read` returns. The walkthrough explains
  [each condition](docs/walkthrough.md#7-the-final-theorem), and `conditions_exist` proves that they can be met together.

**It does not leave you with less to trust.** Rattle's definitions are more than ten times as long as what they replace. The gain is
a cross-check: Rattle's tests on chips and Linux now speak for Kraken too, on this binary.
[What is trusted](docs/trust.md) compares Doppio's theorem and this one, row by row.

It says nothing about instructions that Doppio does not use, or about what status 1 or 2 means. Nor does it say that any run ends
with status 0. That is [shown by running it](docs/checks.md#doppio-on-rattles-executable-model).

## Related work

[x86-crosscheck](https://github.com/Vivek0712/x86-crosscheck) by Vivek Raja was published first, on December 29, 2026. It asks the
same question of the same binary, and the two projects were made independently. It finds the same exception and the same agreement of
the decoders. It proves the 102 of 171 instruction forms that have no memory operand, one instruction at a time, and tests the
others. It also runs its test cases on an Intel and an AMD processor, which this project does not do. This project proves the forms
with memory operands too, and carries Doppio's theorem over to a whole process.

[Related work and dates](docs/related.md) has the other comparisons of Kraken, and when each result here was proved.

## Where to read on

| | |
|---|---|
| [What the theorem says](docs/walkthrough.md) | For anyone who can read a little code: from four instructions to the final statement |
| [What is trusted](docs/trust.md) | Doppio's theorem and this one, side by side |
| [How the proof works](docs/proof.md) | For readers of Lean: seven ideas, each with the definition and the proof to read, and a map of the folders |
| [Along a run](docs/runs.md) | The hardest argument: why a `ret` always goes back to a call |
| [The Linux process](docs/linux.md) | The simulation of the process and its system calls |
| [What was checked](docs/checks.md) | Every check, with its date, machine and result, and the versions |

## Who made this

Claude, a language model, wrote the proofs, the scripts and these pages. George Zhang set the direction. No person has read all of
the proofs. The result does not rest on that: Lean's kernel checks every line.

## Licence

[Apache 2.0](LICENSE), like Doppio and Rattle. Some files adapt text of theirs and say so at the top. Six lines quoted from Kraken
are under its MIT licence. [NOTICE](NOTICE) has the list.
