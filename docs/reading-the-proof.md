# How the proof works, in seven stops

For a reader who knows some Lean and wants to learn from the proof. Each stop names one idea, the definition to read, and
one proof that shows it at work. [walkthrough.md](walkthrough.md) explains what the final theorem says, not how it is proved.

The whole is a **simulation**: two machines go side by side, a relation between their states holds at each step, and so
what is proved of one machine holds of the other. Here the first machine is Doppio's model (Kraken's processor and a contract
for Linux), and the second is Rattle's model.

## 1. When two states agree

Read `Rel` and `MemRel` in `Agree/Rel.lean`, about 20 lines. Kraken's state has registers, flags and a map from addresses to
bytes. Rattle's also has page tables, access rights and other threads. `Rel` asks for the same registers and flags. `MemRel`
says of each byte in Kraken's map that it is mapped, readable, equal, and changed by nobody else. Nothing is said of the
bytes that only Rattle has.

## 2. When one instruction agrees

Read `Allows` in `Agree/Rel.lean` and `Covers` in `Agree/Instructions.lean`. Neither model gives one next state: flags may be
undefined, and Rattle's processors differ. So an instruction is described by what holds after **every** outcome, which is
Dijkstra's weakest precondition. `Covers` says that whatever Kraken's model guarantees after the instruction holds after
Rattle's, too. In other words, Rattle's outcomes are among Kraken's. One kind is left out: a page fault on a mapped address, after
which the instruction starts again. Stop 5 deals with it.

Proof to read: `covers_mov`, five lines. The rules for operands (`At.right`, `At.write`) do the work, and the same rules serve
every instruction. Then `covers_unary` in `Agree/Arithmetic.lean`, where the flags have to be equal as well.

## 3. When the bytes mean the same

Two decoders read the same file. Lean's kernel compares them on each different string of bytes once (`agrees` in
`Agree/DecodeCheck.lean`), and the strings go into a search tree. One walk over the code (`Walk` in `Agree/Sweep.lean`)
then visits all 62,626 instructions and looks each up. The walk is a **proof by computation**: `sweep` is a function that
returns a Boolean, `Walk.of_stretch` proves once what `true` means, and Lean's kernel runs it (`decide +kernel`). `reads` in
`Agree/Reads.lean` puts stops 2 and 3 together.

## 4. What must hold along the run

Three things are true of Doppio's runs but not of all states: control is where an instruction begins, `bsr` finds no zero,
and each `ret` goes back to a call. There are two ways of showing such things here.

* **A local invariant.** `Inv` in `Bsrl/Main.lean` says that control is outside the guard of each `bsrl`, or inside with the
  register as the guard has left it, and `inv_step` that one step keeps this. The kernel checks its conditions for the whole
  binary in the same walk as in stop 3.
* **Many layouts at once.** Doppio's theorem holds for every choice of the lengths of the instructions. Suppose that a `ret`
  went to an address that is not after a call. Choose the lengths so that no instruction begins there, and the same run is
  stuck, which the theorem excludes. Read [runs.md](runs.md), then `Family` and `Family.runs` in `Agree/AlongRuns.lean`.

## 5. From one step to a whole run

Read `Tree` and `Here` in `Agree/ProcessRun.lean`. Doppio proves `Eventually step Q p`: every run from `p` comes to a state
with `Q`. The proof is a tree in which every path is finite, so it can serve as a plan (`Tree`) that the process in Rattle's
model follows. `Here` is the relation of stop 1 with the program counter, the code pages and the kernel added.
`cycles_instruction` and `cycles_call` are the two kinds of step, and `Here.restarts` is the page fault. `follows` puts them
together, and `carried` is the simulation theorem.

## 6. What the kernel does

A system call is one step in Doppio's model and a long program in Rattle's. Read `Linked` in `Agree/ProcessKernel.lean` with the
table in [kernel.md](kernel.md): it is the invariant that holds between two calls. Then read one call from beginning to end.
`Agree/ProcessWrite.lean` is the shortest. `Agree/ProcessMadvise.lean` shows a call that changes the address space.

## 7. Putting it together

`Agree/Final.lean`, about 190 lines. `Conditions` lists what is assumed, `doppio_on_linux` applies `doppio_carried` to
stops 3 to 6, and `conditions_exist` shows that the assumptions can be met.

## If you want to change something

* Another instruction: `translate` in `Agree/DecodeTranslate.lean`, a `covers_…` lemma next to those of its kind, and a case in
  `covers_operation` in `Agree/All.lean`.
* Another binary: `harness/setup.sh` writes the tables of bytes. The lemmas about instructions stay as they are. What is
  particular to Doppio is in `Bsrl/`, `Agree/Along*`, `Agree/Calls*` and `Agree/Process*`.
* `doppio_on_linux_proved` takes much longer to check than the rest, so build `Agree` and `Bsrl` first.
