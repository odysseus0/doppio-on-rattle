# What the theorem says

This page follows four instructions of Doppio from the binary to the final theorem. It needs no Lean, and takes about 15 minutes.
[How the proof works](proof.md) is a page of its own.

The example is a file with one theorem, `Nat.ble (Nat.gcd 12 18) 6 = true`, proved by `rfl`: gcd(12, 18) ≤ 6. Doppio accepts it,
and so does con-leche, the checker that Doppio's own theorem refers to.

## 1. Four instructions of Doppio

Doppio carries con-leche's definition of `gcd` as a table inside its binary, and uses it to check the file's definition before it
computes any `gcd` itself. One row of the table is `["a",12,9]`: apply term 12 to term 9. Doppio reads such a number four
characters at a time. Here it holds `12,9`, and has to find out where the number ends.

Four instructions do that
([source](https://github.com/leanprover/doppio/blob/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47/checker/asm/pn_blob.s#L40-L45)). The
values are from a debugger, with the released binary stopped on this row on an Intel Xeon:

| Instruction | What it does | After it |
|---|---|---|
| `andl $0x80808080, %edx` | leaves one bit for each character that is not a digit | `edx = 0x00800000`: the third one, the comma |
| `je` | jumps away if `edx` is zero, that is, if all four are digits | does not jump |
| `bswapl %edx` | reverses the four bytes, so that the first character is on top | `edx = 0x00008000` |
| `bsrl %edx, %ecx` | "bit scan reverse": the position of the highest bit that is set | `ecx = 15` |

There are 31 - 15 = 16 empty bits above that position, which is two characters. So the number is `12`. (Two more instructions
stand between `je` and `bswapl`, for a leading zero. They do not touch `edx`.)

## 2. A model gives a set of outcomes

`bsrl` also changes six flags, single bits that a later jump can test. Intel's manual fixes one of them, ZF, which says that the
source was zero. It leaves the other five undefined. So a model of the processor cannot name one next state. Kraken, the model in
Doppio's proof, says
([source](https://github.com/leanprover/doppio/blob/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47/kraken/f354d1e3/Kraken/X64/Semantics.lean#L797-L802)):

```lean
| .bsr dst src =>
  src.interp s p (fun a s =>
  undefined (fun (status : StatusFlags) =>
  let zf := a == 0
  let s := if zf then s else s.setReg dst (BitVec.ofNat w.bits (w.bits - 1) - a.clz)
  next { s with status := { status with zf } }))
```

`undefined (fun status => …)` means "for any value of `status`". Five free flags make 32 outcomes. The Xeon did one of them: it set
PF and cleared the other four.

Doppio's proof does not know which outcome a chip picks, so it had to hold for all 32. This is why a model may safely allow too much,
and why it is dangerous for it to allow too little.

## 3. Comparing two models

[Rattle](https://github.com/anthropics/rattle) has another model of the same processor. Put the two side by side, with the same
registers, flags and memory at the start:

```text
   Rattle:   r  ───── bsrl ─────▶  r'     take any outcome that Rattle allows
             │                     ┊
           agree                 agree
             │                     ┊
   Kraken:   k  ───── bsrl ─────▶  k'     then Kraken allows an outcome that agrees with it
```

Solid lines are given, and dotted ones are what one has to prove. This is called a **forward simulation**. For one instruction it
says that Rattle's set of outcomes is inside Kraken's. For the `bsrl` above on an Intel processor, Rattle allows 2 outcomes:
PF set or clear, and the other four flags clear. Both are among Kraken's 32.

The direction matters. Doppio's proof covers everything that Kraken allows, so it covers any part of it. If Rattle allowed
something that Kraken does not, nobody would have proved anything about that outcome.

## 4. The one place where it fails

Now let the source of `bsrl` be zero. No bit is set, so there is no position to write, and both models leave `ecx` alone. But `ecx`
is the lower half of `rcx`, which has 64 bits, and a footnote in Intel's manual says that some older processors clear the upper
half. Rattle allows both behaviours for an Intel chip that it knows only from the manual. Kraken allows one.

Here are both models, cut down to two registers, two flags and an Intel chip. It can be run at
[live.lean-lang.org](https://live.lean-lang.org).

```lean
structure State where
  rcx : BitVec 64
  edx : BitVec 32
  zf : Bool
  cf : Bool
deriving DecidableEq, Repr

def topBit (x : BitVec 32) : BitVec 64 := (31 - x.clz).setWidth 64

def kraken (s : State) : List State :=
  if s.edx = 0#32 then
    [{ s with zf := true, cf := false },
     { s with zf := true, cf := true }]
  else
    [{ s with rcx := topBit s.edx, zf := false, cf := false },
     { s with rcx := topBit s.edx, zf := false, cf := true }]

def rattle (s : State) : List State :=
  if s.edx = 0#32 then
    [{ s with zf := true, cf := false },
     { s with rcx := s.rcx &&& 0xffffffff, zf := true, cf := false }]
  else
    [{ s with rcx := topBit s.edx, zf := false, cf := false }]

def covered (s : State) : Bool := rattle s ⊆ kraken s

/-- The row of the table above. -/
def row : State :=
  { rcx := 0x7005, edx := 0x00008000, zf := false, cf := false }

/-- A source of zero, with a bit set in the upper half of `rcx`. -/
def zero : State :=
  { rcx := 0x100000000, edx := 0, zf := false, cf := false }

#eval covered row   -- true
#eval covered zero  -- false

/-- If the source is not zero, Kraken allows whatever Rattle allows. -/
theorem bsr_covered (s : State) (h : s.edx ≠ 0#32) : rattle s ⊆ kraken s := by
  simp [rattle, kraken, h]

/-- `andl` and `je` before the `bsrl`: it runs only if a bit is left. -/
def guarded (bsr : State → List State) (s : State) : List State :=
  let x := s.edx &&& 0x80808080#32
  if x = 0#32 then
    [{ s with edx := x, zf := true, cf := false }]
  else
    bsr { s with edx := x, zf := false, cf := false }

/-- With this guard, no condition on the state is needed. -/
theorem guarded_covered (s : State) : guarded rattle s ⊆ guarded kraken s := by
  by_cases h : s.edx &&& 0x80808080#32 = 0#32
  · simp [guarded, h]
  · simpa [guarded, h] using bsr_covered _ h
```

Without the condition `s.edx ≠ 0#32`, `bsr_covered` is false: Rattle has an outcome with the upper half of `rcx` cleared, and Kraken
has none. In the full models this is a theorem, too. `bsr_agrees_iff` in
[`Agree/Instr/ScanWitness.lean`](../Agree/Instr/ScanWitness.lean) says that the two agree on this instruction exactly for the
processors that keep the upper half, and `bsr_differs_closed` gives a machine on which they differ.

This is a difference between two readings of a manual. None of the eleven chip families that Rattle
[lists by name](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/x86/lean/X86/Chip/Standing.lean#L226)
clears the upper half.

## 5. Why Doppio never meets it

Doppio has four 32-bit `bsrl`. All are in this routine, each behind the same guard. `guarded_covered` shows the point in small: the
`bsrl` alone is not covered, but `andl`, `je` and `bsrl` together are, whatever the state at the start. (The `bswapl` in between
cannot turn a nonzero number into zero.)

The small version always starts at the `andl`. In the real binary, something could jump past the `je`, straight to the `bsrl`, and
the proof has to exclude that. Every jump and call names its target, and none of these targets is inside a guard. The target of
a `ret` comes from the stack, so it takes a fact about the whole run: each `ret` goes back to the address after a `call`.

So the theorem is about the states that Doppio reaches, and not about all states. `Good` in
[`Agree/Along/Good.lean`](../Agree/Along/Good.lean) lists what is known of them.

## 6. From one instruction to the whole process

The binary has 62,626 instructions. Each has its square, which includes the reading of the bytes: both decoders see the same
instruction. Squares fit next to each other, so any run of the program in Rattle's model has a matching run in Kraken's.

Three things in a real process are not instructions of Kraken's: the start, when `execve` loads the file; the six Linux calls that
Doppio makes; and a page fault, after which an instruction starts again. Each gets a square of its own.

For the Linux calls, Doppio's authors wrote down by hand what each of them may do. In this proof that list is no longer an
assumption. Rattle has a model of Linux, and whatever it answers is shown to be on the list. Two of these squares needed facts that
Doppio's theorems do not state: Doppio never writes zero bytes, and it gives back only memory that is mapped. Both are proved
(`CallFacts`).

## 7. The final theorem

This is `doppio_on_linux` in [`Agree/Final.lean`](../Agree/Final.lean), without its implicit arguments:

```lean
theorem doppio_on_linux
    (doppio : DoppioProved code ro)
    (ready : Conditions h launch W waits)
    (start : Start h W doppioFile launch s) :
    Defined x86Isa h.config (kernel .any scope) W s ∧
    Partial x86Isa h.config (kernel .any scope) W s
      (fun _ => MayEnd launch) ∧
    (¬ waits →
      Total x86Isa h.config (kernel .any scope) W s
        fun _ => MayEnd launch)
```

`h` is the machine, `launch` the command line and its surroundings, and `W` the world that answers the system calls. `s` is the state
right after `execve` loaded `doppioFile`, which is the released binary byte for byte. Three things follow:

- **`Defined`:** the process never does anything that Rattle's model leaves undescribed.
- **`Partial … MayEnd`:** if it ends, it ends in one of two ways.
  - By an exit. If the status is 0, exactly one file was opened, the one on the command line, and it was read to its end. The bytes
    that `read` delivered are declarations that con-leche accepts and that have a model.
  - By SIGPIPE or SIGXFSZ, when the output pipe closes or a file size limit is hit. So it never ends by a crash such as SIGSEGV or
    SIGILL.
- **`Total`:** if the system calls are sure to answer, it does end.

"Have a model" is why anyone cares: a file with a model cannot prove `False`.

`Conditions` is what is assumed about the launch and the world:

| Field | In words | When it fails |
|---|---|---|
| `honest` | nothing outside acts on the process, and its calls can be answered | `kill`, Ctrl-C, a debugger, the out-of-memory killer |
| `output` | standard output and standard error are open | `doppio file >&-` |
| `passes` | a seccomp filter, if there is one, lets the six calls through | a strict sandbox |
| `room` | 8 bytes below the first stack pointer are mapped | possible with a tiny stack limit or a huge number of arguments; proved to hold for 8 MiB and up to 15,000 arguments and environment strings |
| `cmov` | the processor has the instruction CMOV | never on a 64-bit PC |
| `loose` | three optional promises about Linux are not used | never; leaving them out makes the theorem stronger |

`conditions_exist` proves that all six can hold at once, so the theorem is not empty.

The statement also names Rattle's default allocator, `.any`. It may refuse a request for memory, but memory that was granted can always
be used. Rattle has a stricter allocator that ends a process with SIGKILL when too much memory is touched. The theorem does not cover it,
so "memory does not run out" is an assumption too.

`honest` says nothing about the bytes that `read` returns. If the disk returns wrong bytes, the theorem still holds, and speaks of
those bytes. (One fine point is Doppio's own: an axiom named `sorryAx` is not counted among the declarations, and any use of it is
refused.)

## 8. What one still has to trust

1. **Rattle's model is like real processors and Linux.** Its authors test that. It cannot be proved.
2. **The six conditions** above, and that memory does not run out.
3. **The words of the conclusion:** con-leche's definitions of "accepts" and "has a model", and that a set theory with universes
   exists.
4. **Lean's kernel**, its three standard axioms, and that Lean runs as a 64-bit program.
5. **In what `check.sh` checks, also `DoppioProved`:** Doppio's own theorems, as a hypothesis. Kraken and Doppio's list of Linux
   calls are still inside it. A longer build puts Doppio's proof in its place, and then both are gone from the statement.

Nobody has to trust whoever wrote the Lean proofs. [What is trusted](trust.md) has the full table.

The new theorem does not protect against a mistake in Kraken by itself. On every run of this binary, Rattle allows only what
Kraken allows. So if a chip did something that Kraken leaves out, Rattle would leave it out as well, and neither theorem would speak
about that run. What is gained is evidence: the tests of Rattle's authors on server chips and Linux now speak for Kraken on this
binary, too.
