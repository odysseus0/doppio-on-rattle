# How the proof works

For readers of Lean. [What the theorem says](walkthrough.md) comes first: its square, the one exception and the final statement are
taken as known here. Each section has one idea, the definition to read, and a proof that shows it at work.

The whole is a **forward simulation**. The first machine is Doppio's model (Kraken's processor and a contract for Linux), the
second is Rattle's model. The square of the walkthrough is sections 1 and 2.

## 1. When two states agree

Read `Rel` and `MemRel` in `Agree/Model/Rel.lean`, about 20 lines. Kraken's state has registers, flags and a map from addresses to
bytes. Rattle's also has page tables, access rights and other threads. `Rel` asks for the same registers and flags. `MemRel`
says of each byte in Kraken's map that it is mapped, readable, equal, and changed by nobody else. Nothing is said of the
bytes that only Rattle has.

## 2. When one instruction agrees

Read `Allows` in `Agree/Model/Rel.lean` and `Covers` in `Agree/Instr/Covers.lean`. An instruction is described by what
holds after **every** outcome, which is Dijkstra's weakest precondition. `Covers` says that whatever Kraken's model guarantees
after the instruction holds after Rattle's, too. In other words, Rattle's outcomes are among Kraken's. One kind is left out: a
page fault on a mapped address, after which the instruction starts again. Section 5 deals with it.

Proof to read: `covers_mov`, five lines. The rules for operands (`At.right`, `At.write`) do the work, and the same rules serve
every instruction. Then `covers_unary` in `Agree/Instr/Arithmetic.lean`, where the flags have to be equal as well.

## 3. When the bytes mean the same

Two decoders read the same file. Lean's kernel compares them on each different string of bytes once (`Agrees` in
`Agree/Decode/Check.lean`), and the strings go into a search tree. One walk over the code (`Walk` in `Agree/Sweep/Walk.lean`)
then visits all 62,626 instructions and looks each up. The walk is a **proof by computation**: `sweep` is a function that
returns a Boolean, `Walk.of_stretch` proves once what `true` means, and Lean's kernel runs it (`decide +kernel`). `reads` in
`Agree/Reads.lean` puts sections 2 and 3 together.

## 4. What must hold along the run

Three things are true of Doppio's runs but not of all states: control is where an instruction begins, `bsr` finds no zero,
and each `ret` goes back to a call. There are two ways of showing such things here.

* **A local invariant.** `Inv` in `Agree/Bsrl/Main.lean` says that control is outside the guard of each `bsrl`, or inside with the
  register as the guard has left it, and `inv_step` that one step keeps this. The kernel checks its conditions for the whole
  binary in the same walk as in section 3.
* **Many layouts at once.** Doppio's theorem holds for every choice of the lengths of the instructions. Suppose that a `ret`
  went to an address that is not after a call. Choose the lengths so that no instruction begins there, and the same run is
  stuck, which the theorem excludes. Read [runs.md](runs.md), then `Family` and `Family.runs` in `Agree/Along/Runs.lean`.

## 5. From one step to a whole run

Read `Tree` and `Here` in `Agree/Process/Run.lean`. Doppio proves `Eventually step Q p`: every run from `p` comes to a state
with `Q`. The proof is a tree in which every path is finite, so it can serve as a plan (`Tree`) that the process in Rattle's
model follows. `Here` is the relation of section 1 with the program counter, the code pages and the kernel added.
`cycles_instruction` and `cycles_call` are the two kinds of step, and `Here.restarts` is the page fault. `follows` puts them
together, and `carried` is the simulation theorem.

## 6. What the kernel does

A system call is one step in Doppio's model and a long program in Rattle's. Read `Linked` in `Agree/Process/Kernel.lean` with the
table in [linux.md](linux.md#the-invariant): it is the invariant that holds between two calls. Then read one call from beginning to end.
`Agree/Process/Write.lean` is the shortest. `Agree/Process/Madvise.lean` shows a call that changes the address space.

## 7. Putting it together

`Agree/Final.lean`, about 190 lines. `Conditions` lists what is assumed, `doppio_on_linux` applies `doppio_carried` to
sections 3 to 6, and `conditions_exist` shows that the assumptions can be met.

## Where the proofs are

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

## To change something

* **Another instruction:** `translate` in `Agree/Decode/Translate.lean`, a `covers_…` lemma next to those of its kind in `Agree/Instr`,
  and a case in `covers_operation` in `Agree/Instr/All.lean`.
* **Another binary:** `harness/setup.sh` writes the tables of bytes. The lemmas about instructions stay as they are. What is particular
  to Doppio is in `Agree/Bsrl`, `Agree/Along`, `Agree/Calls` and `Agree/Process`.
