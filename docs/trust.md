# What is trusted, before and after

Doppio's README has a table of what one trusts when Doppio says yes. This page goes through the same rows for
`doppio_on_linux_proved`, the theorem over Rattle's model with Doppio's proof in place. "Definitions" are what the
statement rests on, so what a reader has to read or trust; proofs are not counted.

`check.sh` checks `doppio_on_linux`, which takes Doppio's theorems as a hypothesis (`DoppioProved`). Kraken and the
contract are still in that statement. They are gone when Doppio's proof is put in
(`lake build Agree.Along.Binary`, 50 minutes on a MacBook).

| | Doppio's theorem | The theorem here |
|---|---|---|
| The processor | Kraken, Doppio's decoder, one line for the conditional jump | Rattle's x86 model with its decoder. **Kraken and Doppio's decoder are gone from the statement** |
| Which bytes run | "every instruction comes from the file", taken as given | proved: instructions are fetched through the process's address space, from executable pages that the loader filled and that nothing writes |
| Linux at the six calls | Doppio's contract, 116 lines | Rattle's kernel model. The contract is now a lemma |
| The start of the process | Doppio's description `Entry` | Rattle's model of `execve` and its ELF loader. `Entry` is now a lemma |
| Nobody else writes to memory; permissions, signal handlers, alignment-check flag | taken as given, or left out | in the model, and proved harmless, in a world that does not act on the process |
| `read` gives the bytes of your file | no Lean statement | the same. The theorem speaks of the bytes in the replies to `read` |
| The file is the file of the theorem | its SHA-256 is in the statement | `check.sh` compares all bytes |
| What "accepted" and "has a model" mean | con-leche's definitions | the same |
| A set theory with universes exists; Lean's kernel and three axioms; Lean is a 64-bit program | yes | the same. con-leche accepted this proof too, before the cleanup of 2026-12-26 |

The two theorems are not independent. In a launch that meets `Conditions`, the proof shows that every run of this
binary in Rattle's model, unless a signal ends it, is a run of Doppio's model (Kraken, its decoder, the contract,
`Entry`). So if Doppio's model misses something that a real machine does on such a run, Rattle's model misses it too. What
is gained is that Rattle's tests on chips and Linux now speak for Doppio's model as well, next to what already did: Kraken
is fuzzed against Intel's emulator, and Doppio tested every instruction form of its binary but `syscall` on a processor.

## What got bigger

- **The definitions.** Processor and Linux took about 3,900 lines before (Kraken 3,000, Doppio 900). Now it is about
  45,000 lines (Rattle's processor 32,300, its Linux 12,500, a few hundred of its demo and of ours). Nobody will read
  them for this theorem. What speaks for them is testing against real processors and Linux. Rattle's authors describe
  these tests but do not publish them, and the chips were server processors only.
- **The conditions on the launch.** Doppio's theorem holds for any start that fits `Entry`. This one asks for open
  descriptors 1 and 2, a seccomp filter that passes the six calls, and room below the stack pointer (`Conditions`).
- **How it may end.** SIGPIPE and SIGXFSZ are possible ends. Doppio's theorem says that every run comes to its exit,
  because its contract leaves out calls that end the process.
- **A patched Rattle.** The model was moved from Lean 4.33 to 4.37: one renamed variable in `setns`, which Doppio does
  not call, and two rewrites in proofs.

## What was words and is now Lean

- **What is excluded outside.** No signal from another process or a terminal, no tracer, no out-of-memory kill. Doppio
  says this in words at the head of `Doppio/Start/Os.lean`. Here it is a hypothesis (`Honest`).

## Not in either theorem

Speed, the claim that a correct file is accepted, and that any run ends with status 0.
