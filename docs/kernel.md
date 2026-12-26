# The kernel between two system calls

`Agree/ProcessKernel.lean` has the invariant `Linked`, the concrete `Around` (`surroundings`), the `goal`,
and all that is assumed of the world (`Honest`). `ProcessKernelCalls.lean`, `ProcessReply.lean` and `ProcessSpace.lean` have
the rules for a call.
`ProcessKernelStart.lean` proves that the invariant holds of the process that Rattle's `Loaded` describes (`linked_start`).

`Base` is what never changes: the pages, stack range, vDSO range and open descriptors at the start, and `frames`, a
number above every frame then in use. It also says that Doppio's start memory has every byte that was readable
(`whole`), and that the program's image is readable (`image`).

## The invariant

| Field of `Linked` | Says | Needed by |
|---|---|---|
| `passes` | seccomp lets the five calls pass | all, at the entry |
| `noHandlers`, `unwoken` | no signal handler; no wake without a signal | all, on the way back; `write`, `openat` for a signal |
| `loose` | descriptors need not be lowest, no known limit, users not followed | `openat`, `read`, `write` |
| `table` | no descriptor call under way; 1 and 2 are live and of unknown kind; before `openat` only start descriptors are live; the input is live, `named`, read only | the same |
| `calm` | no call is changing the space; no expected faults, no seeds | `mmap`, `madvise` (`changingSpace`) |
| `private'`, `unlocked` | no mapped files, shared frames, locks or seals | `mmap`, `madvise`; way back |
| `used` | a mapped page is in user memory, its frame below `nextFrame` | `mmap` (`Apart`); instructions (`zeros`) |
| `kept` | start pages are as they were | all: image, code, stack |
| `new` | any other page is readable, writable, `normal`, with a frame from `frames` up | `read`, `madvise` 4 |
| `grown`, `loaded`, `places` | loader and stack frames lie below `frames`; stack and vDSO ranges are fixed | `madvise` 4 (pages are anonymous) |
| `zeros` | unused frames hold zeros | `mmap`, `madvise` 4 |
| `record` | the replies in the trace give Doppio's record of the input: one `openat` succeeded, and the bytes of `read` on its descriptor (`Recorded`) | `openat`, `read`, the goal |

Instructions keep it (`Linked.mem`): only `zeros` speaks of memory, and unused frames have no address.
What follows from it: `Linked.own` (a readable byte of `Own` is in a new page), `.image`, `.free`, `.code`.

## The world

`Honest` has three assumptions: it never acts on the process (`passive`); it covers `openat`, `read` and `write`, and
replies unless the process may wait forever (`covers`); if a reply is sure, one of the shape in the manual page may
come (`offers`). Nothing is assumed of the bytes that `read` gives: `goal` speaks of the bytes in the replies.

## A proof of `Answers … c`

1. `call_wp` goes from `syscall` (Kernel.lean:52) to `toWord (doSyscall …)`, then `syscallReturn` (Return.lean:238).
2. The call. For `mmap` and `madvise` use `Runs`: `Runs.wp`, `Runs.changing`, then the steps (`Runs.get`, `.modifyMm`,
   `.allocate`, …). For the others `toWord_wp`, then `Honest.exchange` with `handOver_wp`, or `Honest.ask_wp`
   if the request changes the state; `incur_wp` for a signal.
3. `finish_wp`, then `Here.same` (pages and memory unchanged) or `Here.back`.

All five calls are proved (`ProcessWrite`, `Madvise`, `Mmap`, `Openat`, `Read`). Of general use: `Here.arguments`
(registers at the entry), `Here.held` and `Here.memory` (Doppio's memory in the kernel's), `no_wrap`,
`Linked.imageBytes`, `Table.since_live`, `Refilled` (new frames for a range of pages, for `mmap` and `madvise`),
`get_steps` and `contains_iff` (changes to a range of pages), `find_spec`.

Paths are in deps/rattle-x86/x86-user/lean/X86User/Linux.

**`openat`**(-100, name, 0). Syscalls.lean:154 clears argument 3. Row: External/Rows.lean:65. `perform`
(External/Marshal.lean:677) → `invoke` (:605) → `pinString` (:85) reads the name byte by byte, at most 4096 →
`onTable` (:563) → `givingFds` (Descriptors.lean:291): the request adds a call to the table (`begin`, :150), the reply
installs the number (`giveFds`, :251; `note`, :197; `give`, :94), which must not be live → `drainThenSend`
(Marshal.lean:409) → `sendAndReceive` (:385) → maybe SIGXFSZ (`raiseOnSelf`, Signal/Pending.lean:296).
*Kept:* `table` from `give` and `note`; `record` from the reply; the rest is unchanged. End with `Here.same`.

**`read`**(fd, buffer, size). Row: Rows.lean:28. `pinOutputs` (Marshal.lean:248) → `onTable` →
`readingSignals` (External/SignalRecords.lean:62), which changes only `readings` → the reply → `unmarshal` (:339),
`scatter` (:333), `store`. No promise about the result applies to a `named` file (External/FdPromises.lean:160).
The world may write more than the result says, also on an error; `ChangedIn` allows it.
*Kept:* the buffer lies in new pages (`Linked.own`), so frames below `frames` stay, and `zeros` by `Linked.mem`;
`record` from the reply. End with `Here.back`.

**`mmap`**(0, size, 3, 0x4022, _, 0). Syscalls.lean:47 → `remapping` (Mm/Remapping.lean:34) → `populating`
(Mm/FileMap.lean:134) → `mmap` (Mm/Mmap.lean:217) → `mapAnonymous` (:146) → `mapWithin` (:110) → `allocateIn`
(Mm/Allocator.lean:271). `AllocRequest.outcome` (Mm/Placement.lean:54) says that the pages were free and in
user memory; `mapFresh` (Mm/Pages.lean:266) gives them the frames from `nextFrame` on. A refusal tells the world,
which changes only the trace. *Kept:* `used`, `new`, `grown` from `mapFresh`; `zeros` as `nextFrame` grows; `remapping`
is emptied at the end; `Apart` since old frames are below `nextFrame`. The new bytes were not in Doppio's memory, since
the pages were not mapped (`Here.held`). End with `Here.back`.

**`madvise`** (proved, `answers_madvise`). Syscalls.lean:70 → Mm/Madvise.lean:183. Advice 14: `setAdvice` (:157)
changes only the history of the allocator and `stack.seam` (`Slight`). Advice 4: `madviseDontneed` (:85) gives each page a
new zero frame, twice (`startDiscard`, :73; `zeroPages`, Mm/Freed.lean:17), and makes it `normal` again (`endDiscard`);
`discard_eq` says so. *Kept:* `used`, `new`, `zeros` and `Apart`, by the same lemmas as for `mmap` (`Linked.refilled`). An error may come after the change.

**`write`**(1 or 2, bytes of the image, size) (proved, `answers_write`). Row: Rows.lean:29. As `openat` without a table
change; SIGPIPE or SIGXFSZ may end the process. End with `Here.same`.

**Start** (`ProcessEntry.lean`). Doppio's start memory is exactly the readable bytes. The launch must have 1 and 2 open
and `lowestFds`, `fdLimit` and `keepsIds` off; these three only add promises, so no real launch is lost.

## Where the contract is not enough

`CallFacts` (used as `Side.calls`) holds two facts that Rattle needs and that neither `kernel` nor `kernelTouch` states:
* `write` has at least one byte. Rattle leaves a `write` of no bytes at a non-user address undefined
  (`demandUserStart`, Marshal.lean:111).
* `madvise` 4 names mapped bytes. `Own` also holds of the vDSO's data pages, which are mapped without rights, and
  there Rattle is undefined (`spareVdso`, Mm/Pages.lean:52). Other unmapped ranges only fail with ENOMEM.

Doppio's proof knows both, but its theorems do not state them. `CallsStart.lean` runs Doppio's proof of its start code
again for a step that asks for them, and `binary_safe_facts` carries them to the bytes. In deps/doppio/Doppio they are at:
* The only `madvise` 4, in `ready_run` (Safe/Calls.lean:307). The range is mapped by `hr.mapped` (field `Area.mapped`,
  Start/State.lean:137) with `hr.whole`, and `cl_parse` unmaps nothing by `hkept` (Calls.lean:223).
* The writes, at Safe/Fail.lean:48, 68, 87 and 299. Three lengths are constants. The one at :68 is `r15`, a constant
  that each failure sets before `die_run`.

Also: a request shows at most 4096 bytes of a name, so `goal` compares names cut there (`cutName`).
Real Linux refuses longer ones; Rattle leaves that to the world.
