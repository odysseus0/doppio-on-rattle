#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
start=$SECONDS
mkdir -p .lake
fail() { echo "FAILED: $1. See .lake/check.log"; exit 1; }
echo "Fetching both projects at their pins and writing the generated files"
bash harness/setup.sh > .lake/check.log 2>&1 || fail "setup"
echo "Building: Lean's kernel checks every proof"
lake build >> .lake/check.log 2>&1 || fail "build"
for example in witness/*.lean; do lake env lean "$example" >> .lake/check.log 2>&1 || fail "$example"; done
if grep -rn "skipKernelTC" Agree Agree.lean --include=*.lean; then fail "the kernel is told to skip a proof"; fi
lake env lean --run harness/Report.lean .lake/doppio.bytes | tee .lake/report.txt
if grep "depends on axioms" .lake/report.txt | grep -vqF "[propext, Classical.choice, Quot.sound]"; then fail "another axiom"; fi
cmp .lake/doppio.bytes deps/doppio/checker/bin/doppio || fail "the theorem is about other bytes"
echo
echo "CHECKED in $(((SECONDS - start) / 60)) minutes: the statement above, with Lean's three standard axioms, about these bytes:"
sha256sum deps/doppio/checker/bin/doppio 2>/dev/null || shasum -a 256 deps/doppio/checker/bin/doppio
