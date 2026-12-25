#!/bin/bash
# Writes Agree.lean, which imports every file in Agree/.
cd "$(dirname "$0")/.."
{
  for f in Agree/*.lean; do echo "import Agree.$(basename "$f" .lean)"; done
  printf '\n/-! Every module of the project. Written by `harness/gen_root.sh`. -/\n'
} > Agree.lean
