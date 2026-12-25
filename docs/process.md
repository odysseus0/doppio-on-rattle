# Doppio's guarantee on Rattle's model of Linux

**Goal.** Take the process that Rattle's model of `execve` makes from Doppio's binary. Every state it can reach is
modelled. It ends only by a signal or by `exit_group`, and with status 0 only if the file it read was
accepted and has a model. If system calls answer, it does end.

**Proved** (`Agree/ProcessDoppio.lean`, `doppio_carried`): this follows from the conclusions of Doppio's two
theorems, `Safety` and `Soundness`, given `Reads`, `Answers` and a start state in the relation `Here`.

## How it works

1. `safe_and_sound` joins the two theorems into one `Eventually`, since both speak of the same runs.
2. A proof of `Eventually` is a plan with finitely many steps (`Tree`). The Rattle thread follows it.
3. `Here p u v` relates a state `p` of Doppio's process to the registers `u` and the view `v` of the
   thread. It has `Rel` (registers, flags, memory), RIP, the code pages, one quiet thread (`Quiet`),
   and a `link` from the record of the input to the kernel's state and the trace.
4. `cycle_lands`: one Rattle cycle (fetch, decode, dispatch) from `Here` ends in a state that Kraken's step allows.
5. `follows` and Rattle's own `adequate` give the statement about whole runs.

`W` is Doppio's `Writable`: bytes not mapped at the start, and the 8 bytes below the first stack
pointer. `late` is `LeftBehind`: flags that a faulting update of memory may leave. The instruction
then starts again from other flags, and `outcomes_again` shows that its outcomes are the same. This is
why the proof uses Rattle's `Refines` and not its simpler `Program` rules, which assume unchanged flags.

## What is left

The invariant that all system calls keep is `Linked` (`Agree/ProcessKernel.lean`, see [kernel.md](kernel.md)). It
holds of the process that Rattle's `Loaded` describes (`linked_start`).

| Part | What it needs | Difficulty |
|---|---|---|
| `Reads` | Proved (`reads`) | Done |
| Side conditions of `safe` | Proved from the statement of Doppio's internal theorem (`binary_safe`), except `CallFacts` | `CallFacts`: medium |
| `exit_group` | Proved (`Quiet.exit`, `exits_accepted`) | Done |
| `write` | Proved (`answers_write`), given `Honest` and `CallFacts` | Done |
| `madvise` | Proved for advice 14 and 4 (`answers_madvise`), given `CallFacts` | Done |
| `mmap` | A place that was free, zeros in unused frames, `Apart` and `MemRel` for the larger space | Medium |
| `openat` | The name read from memory, the new descriptor in `Table`, a signal that may end the process | Medium to hard |
| `read` | The reply of the world is stored in the buffer and added to the record | Hard; the largest of the calls |
| Start | `Here` from Rattle's `Loaded`: registers, command line, the 8 bytes below the stack pointer | Medium |

## Differences between the two models

* **The first stack slot.** `Entry` takes the 8 bytes below the first stack pointer as mapped, "or Linux
  maps them at the first access". Rattle's `Loaded` maps them if `Launch.stackBytes` is at least 8
  (`slot_mapped`). With many thousands of arguments they may be unmapped (`slot_unmapped`), and the first `call`
  grows the stack. The theorem needs that bound, or a proof that growing the stack is harmless.
* **`madvise`.** In words, `Safety` says that `madvise` names only memory the process mapped itself. In
  Lean it says "not mapped at the start", and the contract does not ask that the range is mapped
  (`madvise_unmapped`). Rattle leaves advice 4 undefined if the range meets the vDSO, so `CallFacts` asks that the
  range is mapped. Doppio's proof has this, but does not state it: `Area.mapped`, in `ready_run`
  (`Doppio/Safe/Calls.lean:307`).
* **`write` of no bytes.** Rattle leaves it undefined at an address that is not a user address. Neither the contract nor
  `kernelTouch` excludes it, so `CallFacts` does. Each of Doppio's four writes has a constant, positive length.
* **Signals.** Doppio's contract leaves out a process that a signal ends. In Rattle, `write` and
  `openat` may raise SIGPIPE or SIGXFSZ, so the goal must accept an end by a signal.
