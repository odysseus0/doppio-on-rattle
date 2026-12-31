# The Linux process

`doppio_on_linux` is about the process that Rattle's model of `execve` makes from Doppio's binary. This page says how the proof
follows that process, what it keeps true between two system calls, and how each call goes. All files are in `Agree/Process` unless a
path says otherwise. Read [how the proof works](proof.md) first.

## How the simulation goes

1. `safe_and_sound` joins Doppio's two theorems into one `Eventually`, since both speak of the same runs.
2. A proof of `Eventually` is a plan with finitely many steps (`Tree`). The thread in Rattle's model follows it.
3. `Here p u v` relates a state `p` of Doppio's process to the registers `u` and the view `v` of the thread. It has `Rel`
   (registers, flags, memory), the program counter, the code pages, one quiet thread (`Quiet`), and a `link` from Doppio's record of
   the input to the kernel's state and the trace.
4. `cycle_lands`: one cycle of Rattle's (fetch, decode, dispatch) from `Here` ends in a state that Kraken's step allows.
5. `follows`, and Rattle's own `adequate`, give the statement about whole runs.

An update of memory that faults may leave changed flags behind (`LeftBehind`). The instruction then starts again from other flags,
and `outcomes_again` shows that its outcomes are the same. This is why the proof uses Rattle's `Refines` and not its simpler
`Program` rules, which assume that the flags are unchanged.

| Part | Files |
|---|---|
| Doppio's two theorems imply the result, given the parts below (`doppio_carried`) | `Run`, `Doppio`; `DoppioStep` for one step of Doppio's process |
| Each instruction: decoding and outcomes (`reads`) | `Agree/Reads.lean` |
| Along the run: instruction starts, `bsr`, `ret` and two facts about the calls (`binary_safe_facts`) | `Agree/Along`, `Agree/Bsrl`, `Agree/Calls`; [runs.md](runs.md) |
| The invariant between calls (`Linked`), and that it holds at the start | `Kernel`, `KernelStart` |
| The input as the trace shows it (`handed`, `Recorded`) | `Record` |
| Rules for any call: into it and back; a request and its reply; code that changes the address space | `KernelCalls`, `Reply`, `Space` |
| The calls (`answers_write` and so on) | `Write`, `Madvise`, `Mmap`, `Openat`, `Read`; `Doppio` for `exit_group` |
| What the calls do to pages, descriptors and the buffer | `Frames`, `Discard`, `Pages`, `Descriptors`, `Buffer` |
| The start: Doppio's `Entry` and the relation `Here`, from Rattle's `Loaded` (`start_entry`, `start_here`) | `Start`, `Entry`, `EntryFile` |

## The invariant

`Linked` holds between two system calls. `Base` is what never changes: the pages, stack range, vDSO range and open descriptors at the
start, and `frames`, a number above every frame then in use.

| Field of `Linked` | Says | Needed by |
|---|---|---|
| `passes` | seccomp lets the calls pass | all, at the entry |
| `noHandlers`, `unwoken` | no signal handler; no wake without a signal | all, on the way back; `write`, `openat` for a signal |
| `loose` | descriptors need not be lowest, no known limit, users not followed | `openat`, `read`, `write` |
| `table` | no descriptor call under way; 1 and 2 are live and of unknown kind; before `openat` only start descriptors are live; the input is live, `named`, read only | the same |
| `calm` | no call is changing the space; no expected faults, no seeds | `mmap`, `madvise` |
| `private'`, `unlocked` | no mapped files, shared frames, locks or seals | `mmap`, `madvise`; the way back |
| `used` | a mapped page is in user memory, its frame below `nextFrame` | `mmap`; instructions |
| `kept` | start pages are as they were | all: image, code, stack |
| `new` | any other page is readable, writable, `normal`, with a frame from `frames` up | `read`, `madvise` 4 |
| `grown`, `loaded`, `places` | loader and stack frames lie below `frames`; stack and vDSO ranges are fixed | `madvise` 4 |
| `zeros` | unused frames hold zeros | `mmap`, `madvise` 4 |
| `record` | the replies in the trace give Doppio's record of the input: one `openat` succeeded, and the bytes of `read` on its descriptor (`Recorded`) | `openat`, `read`, the goal |

Instructions keep it (`Linked.mem`): only `zeros` speaks of memory, and unused frames have no address.

**The world.** `Honest` has three assumptions. The world never acts on the process (`passive`). It covers `openat`, `read` and `write`,
and replies unless the process may wait forever (`covers`). If a reply is sure, one of the shape in the manual page may come
(`offers`). Nothing is assumed about the bytes that `read` gives.

## The calls

A proof of `Answers … c` has three parts. `call_wp` goes from the `syscall` instruction to Rattle's `doSyscall`. Then comes the call
itself: `mmap` and `madvise` use the rule `Runs`, and the calls that ask the world use `Honest.exchange` with `handOver_wp`. At the end,
`finish_wp` with `Here.same` (pages and memory unchanged) or `Here.back` returns to the program.

| Call | What Rattle's kernel does | Why the invariant holds after it |
|---|---|---|
| `openat` | reads the name byte by byte, at most 4096; asks the world; the reply is an error or a new descriptor, which must not be live. SIGXFSZ may end the process | `table` from the new descriptor, `record` from the reply; the rest is unchanged |
| `read` | asks the world, and stores the bytes of the reply in the buffer. The world may write more than the result says, also on an error | the buffer lies in new pages (`Linked.own`), so the frames of the start stay; `record` from the reply |
| `mmap` | refuses, or gives pages that were free, with the frames from `nextFrame` on | `used`, `new` and `grown` from the new pages; `zeros` as `nextFrame` grows |
| `madvise` 14 | changes only the history of the allocator | nothing that the invariant speaks of changes |
| `madvise` 4 | gives each page a new frame of zeros. An error may come after the change | the same lemmas as for `mmap` (`Linked.refilled`) |
| `write` | asks the world. SIGPIPE or SIGXFSZ may end the process | nothing changes |

**The start.** Doppio's start memory is exactly the bytes that the process can read. The launch must have descriptors 1 and 2 open, and
`lowestFds`, `fdLimit` and `keepsIds` off. These three only add promises, so no real launch is lost.

## Where the two models of Linux differ

None of these breaks Doppio's theorem.

* **The first stack slot.** `Entry` takes the 8 bytes below the first stack pointer as mapped, "or Linux maps them at the first
  access". Rattle's `Loaded` maps them if `Launch.stackBytes` is at least 8 (`slot_mapped`). If the first stack pointer is at the
  start of the lowest page of the stack they are not mapped (`slot_unmapped`), and the first `call` grows the stack. The theorem asks
  for that bound. A stack limit of at least 8 MiB and at most 15,000 strings are enough (`room_of_few`).
* **`madvise`.** In words, `Safety` says that `madvise` names only memory that the process mapped itself. In Lean it says "not mapped at the
  start", and the contract does not ask that the range is mapped (`madvise_unmapped`). Rattle leaves advice 4 undefined if the
  range meets the vDSO.
* **`write` of no bytes.** Rattle leaves it undefined at an address that is not a user address. The contract does not exclude it.
* **Signals.** Doppio's contract leaves out a process that a signal ends. In Rattle, `write` may raise SIGPIPE or SIGXFSZ, and `openat`
  SIGXFSZ, so the result allows these ends and no other signal.
* **Names.** Rattle's requests show at most 4096 bytes of a file name, so the result compares names cut there.

The two cases of `madvise` and of an empty `write` never happen in Doppio's binary. Its proof knows this, though its theorems do not
say so, and `binary_safe_facts` brings it out ([runs.md](runs.md#two-facts-about-the-system-calls)).
