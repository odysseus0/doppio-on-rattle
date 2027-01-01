# Doppio on Rattle's x86 model

[![Check](https://github.com/odysseus0/doppio-on-rattle/actions/workflows/check.yml/badge.svg)](https://github.com/odysseus0/doppio-on-rattle/actions/workflows/check.yml)

[Doppio](https://github.com/leanprover/doppio) is a Lean proof checker written in x86-64 assembly, with a Lean proof about its
machine code. Such a proof is only as good as its description of the processor. Doppio's comes from
[Kraken](https://github.com/AeneasVerif/kraken). [Rattle](https://github.com/anthropics/rattle) has another one, written by
other people and tested on real processors.

This repository proves in Lean that the two descriptions fit together on Doppio's released binary:

> **On every instruction of the binary, Kraken allows whatever Rattle allows, in every state that a run of Doppio reaches. So
> Doppio's guarantee also holds in Rattle's model of the processor and of Linux.**

It answers a question that Doppio's authors list among their [next steps](https://leanprover.github.io/doppio): "do both models
allow the same outcomes for each instruction Doppio uses?"

New to this? [What the theorem says](docs/walkthrough.md) explains it from four instructions of Doppio, in 15 minutes.

## Results

| Question | Answer | Theorem |
|---|---|---|
| Does Kraken allow every outcome that Rattle allows? | Yes, on all 62,626 instructions, and both decoders read the bytes the same way. `syscall`, which Kraken does not model, is compared with Doppio's own description of Linux | `reads`, `binary_safe_facts` |
| Is there an exception? | One: 32-bit `bsr` with a zero source, on some Intel processors. Doppio has four such instructions, and none of them ever sees a zero | `bsr_differs_closed`, `binary_safe_facts` |
| Does Rattle allow every outcome that Kraken allows? | Not always. Kraken is looser where an instruction leaves flags undefined, and on a `ret` to an address of 2^47 or above | `agrees_binary`, and the table in [`Converse/All.lean`](Agree/Converse/All.lean) |
| What follows for Doppio? | Start the binary with Rattle's `execve`. If the process exits with status 0, the bytes it read are declarations that con-leche accepts and that have a model. It never crashes by a fault of its own | `doppio_on_linux` |

The first direction is the one that a proof over Kraken needs: Doppio's proof covers everything Kraken allows, so it covers
anything Rattle allows within that. (con-leche is the checker, itself proved sound, that Doppio's theorem refers to.)

**The exception.** When the source of `bsr` is zero, Kraken keeps the destination register, as Intel's machine-readable manual
does. A footnote in the printed manual says that some older processors clear the upper half, and Rattle allows both. None of the
chips that Rattle has measured clears it.

## Check it

    bash check.sh

The script downloads Doppio and Rattle at the commits below, has Lean's kernel check every proof, and prints the final
statement with its assumptions and axioms. It also compares the bytes in the theorem with Doppio's released binary. It needs
`git`, `patch`, `python3` and [elan](https://github.com/leanprover/elan), and takes about 5 minutes on an M4 Max and 11 on a Linux
machine with 4 cores and 15 GB of memory.

What a reader has to judge is the statement: `Conditions`, `MayEnd` and `doppio_on_linux` in
[`Agree/Final.lean`](Agree/Final.lean), about 60 lines. [docs/checks.md](docs/checks.md) lists the other checks, among them Doppio
and con-leche on these proofs, and Doppio run on Rattle's executable model.

## What is assumed

- **Doppio's own theorems.** `check.sh` takes them as a hypothesis (`DoppioProved`), because their proof is more than 10,000
  files. `lake build Full` puts that proof in the place of the hypothesis (`doppio_on_linux_proved`), and then neither Kraken nor
  Doppio's description of Linux is left in the statement. This takes about 50 minutes and 29 GB of memory.
- **An ordinary launch.** Standard output and error are open, a seccomp filter lets Doppio's six system calls pass, and the 8 bytes
  below the first stack pointer are mapped (`Conditions`).
- **Nothing interferes from outside.** No `kill`, Ctrl-C, debugger or out-of-memory kill (`Honest`). Nothing is assumed about the
  bytes that `read` returns.
- **Rattle's model matches real processors and Linux.** Its authors test this; it cannot be proved.

`conditions_exist` proves that the conditions can be met together. [docs/trust.md](docs/trust.md) compares, row by row, what one
trusts with Doppio's theorem and with this one.

## What it does not say

- It does not make Doppio's guarantee rest on less. Rattle's definitions are more than ten times as long as what they replace.
  The gain is a cross-check: Rattle's tests on chips and Linux now speak for Kraken too, on this binary.
- It says nothing about instructions that Doppio does not use, or about what status 1 or 2 means.
- It does not say that any run ends with status 0. That is [shown by running it](docs/checks.md#doppio-on-rattles-executable-model).

## Where to read on

| | |
|---|---|
| [What the theorem says](docs/walkthrough.md) | For anyone who can read a little code: from four instructions to the final statement |
| [What is trusted](docs/trust.md) | Doppio's theorem and this one, side by side |
| [How the proof works](docs/proof.md) | For readers of Lean: seven ideas, each with the definition and the proof to read |
| [Along a run](docs/runs.md) | The hardest argument: why a `ret` always goes back to a call |
| [The Linux process](docs/linux.md) | The simulation of the process and its system calls |
| [What was checked](docs/checks.md) | Every check, with its date, machine and result |

The Lean files are in folders by topic:

| Folder | What it proves |
|---|---|
| `Agree/Model` | When a state of Kraken and a state of Rattle agree; operands, memory and flags |
| `Agree/Instr` | Kraken allows what Rattle allows, one family of instructions at a time; `All` puts them together |
| `Agree/Decode`, `Agree/Sweep` | Both decoders agree on the bytes; one walk over all instructions of the binary |
| `Agree/Converse` | The other direction |
| `Agree/Along`, `Agree/Bsrl`, `Agree/Calls` | What holds along every run of Doppio: returns, the four `bsrl`, two facts about system calls |
| `Agree/Process` | Rattle's Linux process follows Doppio's model: the start, the system calls, page faults |
| `Agree/Reads.lean`, `Agree/Final.lean` | The two main theorems |
| `Full` | The final theorem with Doppio's own proof in place |
| `witness` | Examples: states that agree, and why the relation speaks of restarted instructions |
| `harness` | The scripts behind `check.sh`. They also write the Lean files that come from the binary |

## Versions

| | |
|---|---|
| Doppio | commit `519cff12133ef034313107a7b46c8822be52f905`, with the binary of `release-20261224`, SHA-256 `ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa` |
| Rattle | commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`, moved to Lean 4.37 by `harness/rattle-lean-4.37.patch` (one renamed variable, two split rewrites) |
| Kraken, con-leche | the commits that Doppio names: `f354d1e3462ad3c6d4c8a66fa336ea7d6ed831e0`, `e3f386afa3429c9cae6e8f1280710eb23a120683` |
| Lean | 4.37.0 |

## Related work

- **[x86-crosscheck](https://github.com/Vivek0712/x86-crosscheck)** by Vivek Raja was published first, on December 29, 2026. It
  asks the same question of the same binary, and the two projects were made independently. It finds the same exception and the same
  agreement of the decoders. It proves the 102 of 171 instruction forms that have no memory operand, one instruction at a time,
  and tests the others. It also runs its test cases on an Intel and an AMD processor, which this project does not do. This project
  proves the forms with memory operands too, and carries Doppio's theorem over to a whole process.
- **[kraken-x86acl2-refinement](https://github.com/scaraven/kraken-x86acl2-refinement)** proves Kraken's instructions for one
  verifier, and extensions of them, against ACL2's x86isa, for sequential user code without paging or system calls. It already
  names the `bsr` case.
- **Kraken** is fuzzed against Intel's emulator SDE, and its `bugfinders/KrakenSDM` proves instructions against Intel's
  machine-readable manual.
- **Rattle** supplies the rules for Linux processes that the last part of this proof uses, and the proof that they are adequate.

## Who made this, and when

Claude, a language model, wrote the proofs, the scripts and these pages. George Zhang set the direction. No person has read all of
the proofs. The result does not rest on that: Lean's kernel checks every line.

The theorems were proved on December 25, 2026 (UTC), cleaned up on December 26, and published on December 31. The commits up to
then come from a private repository and keep their original dates. Private notes were left out, so the hashes are new, and some
commit messages were reworded. Later changes are exported from that repository automatically, one commit each.

## Licence

[Apache 2.0](LICENSE), like Doppio and Rattle. Some files adapt text of theirs and say so at the top. Six lines quoted from Kraken
are under its MIT licence. [NOTICE](NOTICE) has the list.
