# What was checked

| Check | Result | Machine, date |
|---|---|---|
| **`check.sh` from nothing:** Lean's kernel on every proof, the axioms, the bytes of the binary | passed in 11 minutes; the three standard axioms `propext`, `Classical.choice` and `Quot.sound` | Linux, 4 cores, 15 GB; December 31, 2026 |
| **Doppio itself** on `doppio_on_linux`, `reads`, `agrees_binary` and six more, with all they rest on (348 MB) | accepted in 41 seconds | the same |
| **con-leche** on the same export | accepted in 378 seconds | the same |
| **All three again on GitHub's machine** ([run](https://github.com/odysseus0/doppio-on-rattle/actions/runs/52995586996)) | passed: `check.sh` in 19 minutes, Doppio in 28 seconds, con-leche in 644 seconds | GitHub Actions, `ubuntu-latest`; December 31, 2026 |
| **`doppio_on_linux_proved`**, with Doppio's own proof in place (`lake build Full`) | built from nothing in 96 minutes, with 6 threads at low priority beside other work; the same three axioms. An earlier build on the otherwise free machine took 50 minutes and 29 GB | MacBook Pro, M4 Max; December 31, 2026 |
| **con-leche on `doppio_on_linux_proved`** (an export of 8.9 GB) | accepted in 5 minutes with 34 GB of memory. Run on the proof before it was cleaned up, and not repeated since | MacBook Pro, M4 Max; December 25, 2026 |
| **The binary without Lean:** `python3 harness/disassemble.py`, with `objdump` | the same 62,626 instructions and four `bsrl`, each behind its guard; no jump, call or return address inside a guard, and no indirect jump | Linux; December 31, 2026 |
| **Doppio on Rattle's executable model** (below) | the same status and output as on a real processor, on seven files | Linux; December 25, 2026 |

## Two more checkers on the main theorems

    bash harness/second_opinion.sh

After `check.sh`, this writes the main theorems and all they rest on to one file with `leanexport`, and gives it to Doppio and to
con-leche. Doppio needs Linux on x86-64. con-leche also runs on a Mac. For the theorem with Doppio's own proof in place:

    lake build Full
    MODULE=Full bash harness/second_opinion.sh doppio_on_linux_proved

Doppio has not been run on that larger export.

## Doppio on Rattle's executable model

    bash harness/run_on_model.sh [FILE...]

This runs the binary on the processor and on Rattle's `x86-run`, and compares status and output. Each run takes about 4 minutes and
3 GB, and needs Linux 6.7 or later.

| Input | Status on the processor | Status on the model | Steps on the model |
|---|---|---|---|
| an empty file; `p → q → p ∧ q` | 0; 0 | 0; 0 | 0.4 million each |
| `1 + 1 = 2`; `0 + n = n` | 0; 0 | 0; 0 | 1.1 million each |
| `1 + 1 = 3`; the file of `1 + 1 = 2`, cut off | 1; 1 | 1; 1 | 1.1 million; 0.4 million |
| `Nat.gcd_comm` and all it uses (1.1 MB; not in this repository) | 0 | 0 | 31 million |

`x86-run` cannot run Doppio as it is, since it lists every address of Doppio's 14 GiB buffer in memory.
`harness/x86-run-long-reads.patch` lists the first 16 MiB only and allows larger mappings. No proof covers that patch. `X86_RUN` names a
runner that is already built, `WORK_GIB` sets Doppio's `--work-gib`, and `JOBS` the number of runs at a time.

## Versions

| | |
|---|---|
| Doppio | commit `519cff12133ef034313107a7b46c8822be52f905`, with the binary of `release-20261224`, SHA-256 `ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa` |
| Rattle | commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`, moved to Lean 4.37 by `harness/rattle-lean-4.37.patch` (one renamed variable, two split rewrites) |
| Kraken, con-leche | the commits that Doppio names: `f354d1e3462ad3c6d4c8a66fa336ea7d6ed831e0`, `e3f386afa3429c9cae6e8f1280710eb23a120683` |
| Lean | 4.37.0 |

## What was not checked

- No person has read all of the Lean proofs.
- The instructions were not run on real processors against either model here. Rattle's authors, Kraken's fuzzing and
  [x86-crosscheck](https://github.com/Vivek0712/x86-crosscheck) do that.
