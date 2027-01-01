# Related work and dates

## Other comparisons

- **[x86-crosscheck](https://github.com/Vivek0712/x86-crosscheck)** by Vivek Raja, published on December 29, 2026, asks the same
  question of the same binary. The [README](../README.md#related-work) says what each of the two projects has that the other does not.
- **[kraken-x86acl2-refinement](https://github.com/scaraven/kraken-x86acl2-refinement)** proves Kraken's instructions for one
  verifier, and extensions of them, against ACL2's x86isa, for sequential user code without paging or system calls. It already
  names the `bsr` case.
- **Kraken** is fuzzed against Intel's emulator SDE, and its `bugfinders/KrakenSDM` proves instructions against Intel's
  machine-readable manual.
- **Rattle** supplies the rules for Linux processes that the last part of this proof uses, and the proof that they are adequate.

## Dates

The theorems were proved on December 25, 2026 (UTC), cleaned up on December 26, and published on December 31.

The commits up to then come from a private repository and keep their original dates. Private notes were left out, so the hashes are
new, and some commit messages were reworded. Later changes are exported from that repository automatically, one commit each.
