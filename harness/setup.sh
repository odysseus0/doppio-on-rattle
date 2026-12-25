#!/bin/bash
# Fetches Doppio and Rattle at the pinned commits into deps/, ports Rattle's x86 model to Lean 4.37,
# and writes the generated Lean files. Needs git, elan, python3 and objdump. Then: lake build
set -euo pipefail
cd "$(dirname "$0")/.."
DOPPIO=519cff12133ef034313107a7b46c8822be52f905
RATTLE=3237c1496bb7566637d2bacf51c67d8c984d4e56
fetch() { # url commit directory
  [ -e "$3" ] && return
  git init -q "$3" && git -C "$3" fetch -q --depth 1 "$1" "$2" && git -C "$3" checkout -q FETCH_HEAD
}
mkdir -p deps
fetch https://github.com/leanprover/doppio "$DOPPIO" deps/doppio
fetch https://github.com/anthropics/rattle "$RATTLE" deps/rattle
if [ ! -e deps/rattle-x86 ]; then
  patch -s -p1 -d deps/rattle/x86-model < harness/rattle-lean-4.37.patch
  ln -s rattle/x86-model deps/rattle-x86
fi
[ -d deps/doppio/.lake/packages/Kraken ] || (cd deps/doppio && lake update)
lake build Agree.DecodeTranslate Agree.DecodeInstances
binary=deps/doppio/checker/bin/doppio
lake env lean --run harness/Check.lean "$binary" .lake/instructions.tsv | tail -n 1
python3 harness/gen_parts.py
python3 harness/gen_text.py
python3 harness/gen_accept.py
bash harness/gen_root.sh
objdump -d "$binary" | python3 harness/bsrl_data.py > Bsrl/Data.lean
python3 harness/bsrl_parts.py Bsrl/Data.lean > Bsrl/Parts.lean
