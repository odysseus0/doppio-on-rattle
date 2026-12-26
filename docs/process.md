# Doppio's guarantee on Rattle's model of Linux

**Proved** (`Agree/Final.lean`, `doppio_on_linux`), with Doppio's theorems as a hypothesis (`DoppioProved`;
`Agree/Along/Binary.lean` puts Doppio's proof in, and has been built). Take the process that Rattle's model of
`execve` makes from Doppio's binary. Every state it can reach is modelled. It ends only by `exit_group`, or by SIGPIPE
or SIGXFSZ right after a reply that brought the signal. If the status is 0, exactly one `openat` succeeded, and the
bytes that `read` delivered on its descriptor were accepted and have a model. If system calls answer, it does end.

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

## The parts

| Part | Where |
|---|---|
| Doppio's two theorems imply the result, given the parts below (`doppio_carried`) | `ProcessRun`, `ProcessDoppio`; `DoppioStep` for one step of Doppio's process |
| Each instruction of the binary: decoding and outcomes (`reads`) | `Reads` |
| Along the run: control is at instruction starts, `bsr` sees no zero, `ret` goes below 2^47 (`binary_safe`) | `Along*`, `Bsrl/`; [runs.md](runs.md) |
| Along the run: `write` has a byte, `madvise` names mapped bytes (`binary_safe_facts`) | `Calls*` |
| The invariant between calls (`Linked`, see [kernel.md](kernel.md)), and that it holds at the start | `ProcessKernel`, `ProcessKernelStart` |
| The input as the trace shows it (`handed`, `Recorded`) | `ProcessRecord` |
| Rules for any call: into it and back; a request and its reply; code that changes the address space | `ProcessKernelCalls`, `ProcessReply`, `ProcessSpace` |
| The calls (`answers_write`, `_madvise`, `_mmap`, `_openat`, `_read`; `_exit`) | `ProcessWrite` and so on; `ProcessDoppio` |
| What the calls do to pages, descriptors and the buffer | `ProcessFrames`, `ProcessDiscard`, `ProcessPages`, `ProcessDescriptors`, `ProcessBuffer` |
| The start: Doppio's `Entry` and the relation `Here`, from Rattle's `Loaded` (`start_entry`, `start_here`) | `ProcessEntry*` |

"Along the run" needs more than Doppio's theorem `Safety` says. [runs.md](runs.md) explains where it comes from.

## Differences between the two models of Linux

None of these breaks Doppio's theorem.

* **The first stack slot.** `Entry` takes the 8 bytes below the first stack pointer as mapped, "or Linux
  maps them at the first access". Rattle's `Loaded` maps them if `Launch.stackBytes` is at least 8
  (`slot_mapped`). If the first stack pointer is at the start of the lowest page of the stack they are not (`slot_unmapped`), and the first
  `call` grows the stack. The theorem asks for that bound. A stack limit of at least 8 MiB and at most 15,000 strings are enough (`room_of_few`).
* **`madvise`.** In words, `Safety` says that `madvise` names only memory the process mapped itself. In
  Lean it says "not mapped at the start", and the contract does not ask that the range is mapped
  (`madvise_unmapped`). Rattle leaves advice 4 undefined if the range meets the vDSO. Doppio's proof knows that
  the range is mapped, and `binary_safe_facts` brings it out.
* **`write` of no bytes.** Rattle leaves it undefined at an address that is not a user address. Neither the contract nor
  `kernelTouch` excludes it. Each of Doppio's writes has a positive length, which `binary_safe_facts` also shows.
* **Signals.** Doppio's contract leaves out a process that a signal ends. In Rattle, `write` may raise SIGPIPE or
  SIGXFSZ, and `openat` SIGXFSZ, so the result allows these ends and no other signal.
* **Names.** Rattle's requests show at most 4096 bytes of a file name, so the result compares names cut there.
