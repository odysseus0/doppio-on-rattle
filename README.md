# Doppio on Rattle's x86 model

[Doppio](https://github.com/leanprover/doppio) is a Lean proof checker in x86-64 assembly, with a Lean proof about
its bytes. That proof trusts [Kraken](https://github.com/AeneasVerif/kraken)'s model of the processor and Doppio's own
short contract for seven Linux system calls. [Rattle](https://github.com/anthropics/rattle) has a second, independent
model: the processor chip by chip, with page tables and restarts after faults, and Linux processes on top of it.

This project proves in Lean that on the instructions Doppio uses, whatever Rattle's model allows, Kraken's
allows too, and carries Doppio's guarantee over to Rattle's model. Work in progress.

## Proved

| What | Where |
|---|---|
| Each instruction family Doppio uses: every outcome in Rattle's model is one that Kraken's allows (`Covers`, `CoversWhen`) | `Agree/Instructions`, `Arithmetic`, `Shifts`, `Moves`, `Scan`, `Products`, `Stack`, `Branch` |
| Rattle's decoder reads each of the 62,626 instructions of `checker/bin/doppio` as Doppio's decoder does, on a processor with CMOV (`text_agrees`, `startText_agrees`) | `Agree/Decode*` |
| The two together: at every instruction of the binary, whatever Rattle's model does, Kraken's allows (`reads`). Two conditions depend on the run: a 32-bit `bsr` has a nonzero source, a `ret` goes to an address below 2^47 | `Agree/All`, `Accept*`, `Reads` |
| Those two conditions hold in every run of the binary, and control is always at an instruction start (`binary_safe`). This takes the statement of Doppio's internal theorem `TwoStepOwnVersion37` as a hypothesis | `Agree/Along*`, `Bsrl/` |
| The models differ on `bsr` with a zero source, 32-bit (`bsr_differs`) | `Agree/Scan` |
| Doppio's two theorems imply the same guarantee for a process in Rattle's model of Linux, given the conditions listed in [docs/process.md](docs/process.md) (`doppio_carried`) | `Agree/ProcessDoppio` |
| The invariant of the Linux process, which holds at its start, and the calls `write` and `madvise` ([docs/kernel.md](docs/kernel.md)) | `Agree/ProcessKernel*`, `ProcessWrite`, `ProcessMadvise` |

The proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Where the models differ

- **`bsr` of zero, 32-bit.** Kraken says the destination may keep its old value. Rattle also allows, on a processor
  known only from Intel's manual, that the upper half of the 64-bit register is cleared. No processor that Rattle
  lists by name, Intel or AMD, does that.
- **Jumps to non-canonical addresses.** Rattle faults, Kraken does not ([known](https://github.com/AeneasVerif/kraken/issues/301)).
  So the jump lemmas ask for a target below 2^47.
- **The system calls**: see the end of [docs/process.md](docs/process.md).

## Not proved

- The conditions of `doppio_carried`, listed in [docs/process.md](docs/process.md).
- `Agree/Along/Binary.lean` puts Doppio's own proof in the place of the hypothesis of `binary_safe`. It has not been
  compiled, since it needs Doppio's whole proof. It is not part of `lake build`.
- Doppio's own proof was not rechecked here. Its full build needs more memory than the 15 GB machine used; the
  hash of the binary and the build of the statement were checked.

## Build

    bash harness/setup.sh   # needs git, elan, python3 and objdump; fetches both projects at their pins, ports Rattle's model to Lean 4.37, writes the generated files
    lake build

`harness/rattle-lean-4.37.patch` is the whole port: toolchain files, one renamed variable, two split rewrites.
The table of instructions takes about 20 minutes of processor time.
`witness/` holds an independent review's checks that the statements are not empty.

`Agree/ProcessLinux.lean` adapts lemmas from Rattle's `x86-demo` (Apache License 2.0); its header has the notice.

## Related work

Doppio's authors [say](https://leanprover.github.io/doppio) that they plan to compare Kraken with Rattle's model.
[kraken-x86acl2-refinement](https://github.com/scaraven/kraken-x86acl2-refinement) proves Kraken against ACL2's x86isa,
for sequential user-mode code without paging or system calls. Kraken's `KrakenSDM` compares it with Intel's manual.
New here: chip-by-chip nondeterminism, paging and restarts, decoding of the whole binary, and Linux processes.
