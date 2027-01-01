# What is trusted, before and after

Doppio's README has a table of what one trusts when Doppio accepts a file. This page goes through the same rows for
`doppio_on_linux_proved`, the theorem over Rattle's model with Doppio's own proof in place.

(`check.sh` checks `doppio_on_linux`, which takes Doppio's theorems as a hypothesis, `DoppioProved`. Kraken and Doppio's contract
for Linux are still in that statement. `lake build Full` puts Doppio's proof in, and then they are gone.)

| | Doppio's theorem | The theorem here |
|---|---|---|
| The processor | Kraken, Doppio's decoder, one line for the conditional jump | Rattle's x86 model with its decoder. **Kraken and Doppio's decoder are not in the statement** |
| Which bytes run | "every instruction comes from the file", taken as given | proved: instructions are fetched through the process's address space, from executable pages that the loader filled and that nothing writes |
| Linux at the six calls | Doppio's contract, 116 lines | Rattle's kernel model. The contract is now a lemma |
| The start of the process | Doppio's description, `Entry` | Rattle's model of `execve` and its ELF loader. `Entry` is now a lemma |
| Nobody else writes to memory; permissions, signal handlers, alignment-check flag | taken as given, or left out | in the model, and proved harmless, in a world that does not act on the process |
| `read` gives the bytes of your file | not stated in Lean | the same. The theorem speaks of the bytes in the replies to `read` |
| The file is the file of the theorem | its SHA-256 is in the statement | `check.sh` compares all bytes |
| What "accepted" and "has a model" mean | con-leche's definitions | the same |
| A set theory with universes exists; Lean's kernel and its three axioms; Lean is a 64-bit program | yes | the same |

## What is gained

The two theorems are not independent. In a launch that meets `Conditions`, the proof shows that every run of this binary in
Rattle's model, unless a signal ends it, is a run of Doppio's model: Kraken, its decoder, the contract and `Entry`. So if Doppio's
model misses something that a real machine does on such a run, Rattle's model misses it too.

What is gained is evidence. Rattle's tests on chips and Linux now speak for Doppio's model as well, on this binary. They add to what
already did: Kraken is fuzzed against Intel's emulator, and Doppio's authors tested every instruction form of the binary but
`syscall` on a processor.

## What it costs

- **Longer definitions.** The statement rests on definitions, which a reader has to read or trust. Those of the processor and
  Linux took about 3,900 lines before (Kraken 3,000, Doppio 900), and take about 45,000 now (Rattle's processor 32,300, its Linux
  12,500, a few hundred of its demo and of this repository). Nobody will read them for this theorem. What speaks for them is
  testing. Rattle's authors describe their tests but do not publish them, and the chips were server processors only.
- **More conditions on the launch.** Doppio's theorem holds for any start that fits `Entry`. This one asks for open descriptors 1 and
  2, a seccomp filter that passes the six calls, and room below the stack pointer.
- **Memory that does not run out.** The theorem takes Rattle's default allocator, for which touching granted memory never fails. Doppio
  assumes the same in the words of its contract.
- **Two more ways to end.** SIGPIPE and SIGXFSZ are possible ends here. Doppio's theorem says that every run comes to its exit,
  because its contract leaves out calls that end the process.
- **A patched Rattle.** The model was moved from Lean 4.33 to 4.37: one renamed variable in `setns`, which Doppio does not call, and
  two rewrites in proofs.

One thing that Doppio says in words is now a hypothesis in Lean (`Honest`): no signal from another process or a terminal, no tracer,
no out-of-memory kill.

## In neither theorem

Neither says anything about speed, that a correct file is accepted, or that any run ends with status 0.
