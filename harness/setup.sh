#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
DOPPIO=519cff12133ef034313107a7b46c8822be52f905
RATTLE=3237c1496bb7566637d2bacf51c67d8c984d4e56
fetch() {
  local url=$1 commit=$2 directory=$3
  [ -e "$directory" ] && return
  git init -q "$directory" && git -C "$directory" fetch -q --depth 1 "$url" "$commit" && git -C "$directory" checkout -q FETCH_HEAD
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
python3 harness/gen_wide.py
bash harness/gen_root.sh
python3 harness/bsrl_data.py < .lake/instructions.tsv > Bsrl/Data.lean
python3 harness/bsrl_parts.py Bsrl/Data.lean > Bsrl/Parts.lean
