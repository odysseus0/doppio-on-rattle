# Doppio on Rattle's x86 model

[Doppio](https://github.com/leanprover/doppio) is a Lean proof checker in x86-64 assembly, with a Lean proof about
its bytes. That proof trusts [Kraken](https://github.com/AeneasVerif/kraken)'s model of the processor and a short
contract for six Linux system calls. Its authors [plan](https://leanprover.github.io/doppio) to compare Kraken with the
x86 model of [Rattle](https://github.com/anthropics/rattle): "do both models allow the same outcomes for each
instruction Doppio uses?"

This project answers that in Lean for Doppio's released binary, and carries Doppio's guarantee over to Rattle's model of
the processor and of Linux. New here? Start with [the walkthrough](docs/walkthrough.md), 15 minutes.

## The result

1. **Whatever Rattle's model allows on an instruction of the binary, Kraken's allows too** (`reads` in
   `Agree/Reads.lean`), for all 62,626 instructions, decoding included. This is the direction that a proof over Kraken
   needs. It starts from states in which Kraken's model says something. Two conditions depend on the run, and every run
   of Doppio meets them (`binary_safe_facts` in `Agree/Calls.lean`).
2. **One exception was found: 32-bit `bsr` with a zero source.** Kraken keeps the destination register, as Intel's
   machine-readable manual does. Rattle also lets an Intel processor clear its upper half, because a footnote in the
   printed manual says that some older ones do (`bsr_differs_closed`). None of the Intel chips that Rattle has measured
   does, nor does AMD. Doppio's four `bsrl` never see zero, so its proof stands.
3. **The other way round, Kraken allows more only on instructions that leave flags undefined, and on a `ret` to an
   address of 2^47 or above.** Where the manual leaves a flag open, Kraken allows both values. So does Rattle for a
   processor known only from the manual, except after `bsr` on Intel. For a chip that it has measured, Rattle has the
   chip's own value. On an AMD processor known only from the manual, wherever Kraken's model says something and `ret`
   stays below 2^47, both allow the same outcomes for every instruction of the binary but `syscall`, which Kraken does
   not model (`agrees_binary` in `Agree/ConverseAll.lean`).
4. **Doppio's guarantee holds in Rattle's model** (`doppio_on_linux` in `Agree/Final.lean`), given Doppio's own
   theorems and the conditions on the launch and the outside world [below](#what-is-assumed). Take the process that
   Rattle's `execve` makes from `checker/bin/doppio`. If it exits with status 0, the bytes that `read` delivered from
   the file on its command line are declarations that con-leche accepts and that have a model. Every state it reaches
   is one that the model describes. Only SIGPIPE or SIGXFSZ can kill it, so it never crashes by a fault of its own.

## Check it

    bash check.sh

It fetches both projects at pinned commits, has Lean's kernel check every proof, prints the final statement with its
assumptions and axioms, and compares the bytes in the theorem with Doppio's binary. It took 5 minutes on a
MacBook with an M4 Max, and 11 on a Linux machine with 4 cores and 15 GB of memory. It needs `git`, `patch`,
`python3` and [elan](https://github.com/leanprover/elan). Then read `Conditions`, `MayEnd` and `doppio_on_linux` in
[Agree/Final.lean](Agree/Final.lean), about 60 lines.

## What is assumed

- **Doppio's own theorems, and a check of ours of the form of its text** (`DoppioProved`). `check.sh` takes them as a
  hypothesis, because Doppio's proof has more than 10,000 files. So Kraken and Doppio's contract still appear in that
  statement. `lake build Agree.Along.Binary` puts the proof itself in their place (`doppio_on_linux_proved`), and then
  they do not. That build took 50 minutes and 29 GB of memory on a MacBook, and ended with the same three axioms.
  It was built again after the cleanup of 2026-12-26, with the same result.
- **The launch** (`Conditions`): standard output and error are open, a seccomp filter lets the six calls pass, and 8
  bytes below the first stack pointer are mapped (true with a stack limit of 8 MiB and up to 15,000 arguments and
  environment strings). Two more conditions, `cmov` and `loose`, leave out no real launch.
- **The outside world** (`Honest`): it answers `openat`, `read` and `write`, and does nothing else to the process. So
  no `kill`, Ctrl-C, debugger or out-of-memory kill. Nothing is assumed about the bytes that `read` gives.
- **Rattle's model** matches real processors and Linux, which its authors test and do not prove.

`conditions_exist` proves that the conditions on the launch and the outside world can be met together.
[docs/trust.md](docs/trust.md) compares what
Doppio trusted before with what this theorem trusts.

| Version | |
|---|---|
| Doppio | commit `519cff12133ef034313107a7b46c8822be52f905`. Its binary is the one of `release-20261224`, SHA-256 `ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa` |
| Rattle | commit `3237c1496bb7566637d2bacf51c67d8c984d4e56` |
| Kraken; con-leche | the commits that Doppio names: `f354d1e3462ad3c6d4c8a66fa336ea7d6ed831e0`; `e3f386afa3429c9cae6e8f1280710eb23a120683` |
| Lean | 4.37.0 |

## What it does not say

- That any run reaches status 0. That is shown by experiment: on Rattle's executable model, Doppio gives the same
  status and output as on a real processor, for seven files (`harness/run_on_model.sh`). Six are in `harness/inputs`.
  The export of `Nat.gcd_comm` is not in this folder.
- Anything about instructions or operand forms that Doppio does not use.

## What to read, in order

1. [What the theorem says](docs/walkthrough.md), 15 minutes: from four instructions of Doppio to the final statement.
2. [What is trusted, before and after](docs/trust.md), 5 minutes. This is enough to judge the result.
3. [How the proof works](docs/reading-the-proof.md), seven stops in the Lean files, if you know some Lean and want to learn
   from it or change it. It sends you to [runs.md](docs/runs.md) for the hardest argument, and to
   [kernel.md](docs/kernel.md) for the system calls. [process.md](docs/process.md) is the map of those files.

## Where things are

| What | Where |
|---|---|
| The relation between the states, and the rules for operands, memory and flags | `Agree/Rel`, `Rules`, `Operand`, `Memory`, `Pages`, `Pieces`, `Flags` |
| Agreement of the instructions, by family | `Agree/Instructions`, `Arithmetic`, `Shifts`, `Moves`, `Scan`, `Products`, `Stack`, `Branch` |
| Both decoders on each kind of instruction in the binary | `Agree/Decode*` |
| One visit to every instruction of the binary, and what it shows | `Agree/Accept`, `Sweep`, `Swept`; `Bsrl/Check` |
| All instructions together | `Agree/All`, `Reads` |
| The `bsr` difference, and for which processors | `Agree/ScanWitness` |
| The other direction | `Agree/Converse*`, table in `ConverseAll` |
| What holds along every run: instruction starts, returns, nonzero `bsrl` sources, two facts about the calls | `Agree/Along*`, `Agree/Calls*`, `Bsrl/`; [docs/runs.md](docs/runs.md) |
| One step of Doppio's process | `Agree/DoppioStep` |
| Linux: the simulation, the invariant, the calls, the start | `Agree/Process*`; [docs/process.md](docs/process.md), [docs/kernel.md](docs/kernel.md) |
| The final theorem; the same with Doppio's proof | `Agree/Final`; `Agree/Along/Binary` |

`harness/setup.sh` writes the generated files, which are not in the repository. Most come from the binary.
`Agree/CallsStart.lean` is Doppio's own proof about its start code with a few changes, which `harness/gen_calls.py`
lists. `harness/rattle-lean-4.37.patch` is all that was changed in Rattle: the Lean version, one renamed variable, two
split rewrites. `witness/` shows states at which the two models agree, and why the relation speaks of restarts.
Some files adapt text of Doppio's proof or of Rattle, both under the Apache License 2.0 ([LICENSE](LICENSE)). They say
so at the head.

### Two more checkers

After `check.sh`, `harness/second_opinion.sh` writes the main theorems and all they rest on to one file with
`leanexport` and gives it to Doppio itself and to con-leche. Doppio needs Linux on x86-64. con-leche also runs on a Mac.

| Theorems | Export | Doppio | con-leche |
|---|---|---|---|
| `doppio_on_linux`, `reads`, `agrees_binary` and six more | 348 MB | accepted, 36 seconds on Linux with 4 cores and 15 GB, after the cleanup | accepted, 2 minutes with 5 threads on the MacBook |
| `doppio_on_linux_proved`, with Doppio's own proof | 8.9 GB | not run, for lack of a large Linux machine | accepted, 5 minutes and 34 GB on the MacBook, before the cleanup; not repeated |

For the second row, build `Agree.Along.Binary` first and run
`MODULE=Agree.Along.Binary harness/second_opinion.sh doppio_on_linux_proved`.

### Doppio on Rattle's executable model

`harness/run_on_model.sh [FILE...]` runs the binary natively and on Rattle's `x86-run` and compares status and output.
Each run takes about 4 minutes and 3 GB, and needs Linux 6.7 or later. `x86-run` cannot run Doppio as it is, since it
lists every address of Doppio's 14 GiB buffer in memory. `harness/x86-run-long-reads.patch` lists the first 16 MiB
only and allows larger mappings. No proof covers that patch. `X86_RUN` names a runner that is already built, `WORK_GIB`
sets Doppio's `--work-gib`, and `JOBS` the number of runs at a time.

| Input | Native | Model | Steps on the model |
|---|---|---|---|
| empty file; `p → q → p ∧ q` | 0; 0 | 0; 0 | 0.4 million each |
| `1 + 1 = 2`; `0 + n = n` | 0; 0 | 0; 0 | 1.1 million each |
| `1 + 1 = 3`; the file of `1 + 1 = 2`, cut off | 1; 1 | 1; 1 | 1.1 million; 0.4 million |
| `Nat.gcd_comm` and all it uses (1.1 MB) | 0 | 0 | 31 million |

## Who wrote it

Claude, a language model, wrote the Lean proofs, the scripts and these pages, on December 24 to 26, 2026. George Zhang set the
direction. No person has read all of the proofs. The result does not rest on that: Lean's kernel checks every line, and what a
reader has to judge is the statement and what it assumes.

## Related work

- [x86-crosscheck](https://github.com/Vivek0712/x86-crosscheck) by Vivek Raja, published December 29, 2026, asks the same question of
  the same binary, independently of this work. It proves 102 of the 171 instruction forms, those without a memory operand, and tests
  the others on both models. It also ran 168,320 cases on an Intel and an AMD processor, which we did not. It finds the same
  `bsrl` exception and the same agreement of the decoders. It works one instruction at a time and leaves out `syscall`.
- [kraken-x86acl2-refinement](https://github.com/scaraven/kraken-x86acl2-refinement) proves Kraken's instructions for
  one verifier, and extensions of them, against ACL2's x86isa: sequential user code, without paging or system calls. It
  already names the `bsr` case.
- Kraken is fuzzed against Intel's emulator SDE. Its repository also has `bugfinders/KrakenSDM`, which proves the
  instructions in its scope against Intel's machine-readable manual.
- The rules for Linux processes, and the proof that they are adequate, are Rattle's.

What this adds: proofs for the memory operands, `push`, `pop`, `call` and `ret` too, a model with chip-by-chip choices, page rights and restarts after faults, both directions, and a whole
third-party binary, down to its system calls and its start.
