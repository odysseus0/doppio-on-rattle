#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
{
  find Agree -name '*.lean' | LC_ALL=C sort | sed 's/\.lean$//; s/\//./g; s/^/import /'
  printf '\n/-! Every module of the library. Written by `harness/gen_root.sh`. -/\n'
} > Agree.lean
