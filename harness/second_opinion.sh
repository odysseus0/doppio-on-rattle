#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
theorems=("$@")
[ $# -gt 0 ] || theorems=(doppio_on_linux doppio_accepts doppio_never_crashes doppio_correct conditions_exist
  reads agrees_binary bsr_differs_closed bsr_agrees_iff)
tools=$(lake env printenv LEAN_SYSROOT)/bin
export_file=.lake/theorems.ndjson
lake env "$tools/leanexport" "${MODULE:-Agree}" -- "${theorems[@]/#/Agree.}" > "$export_file"
echo "$(wc -c < "$export_file") bytes, axioms:"
python3 harness/axioms.py "$export_file"
for checker in deps/doppio/checker/bin/doppio "$tools/con-leche"; do
  start=$SECONDS
  status=0
  "$checker" "$export_file" > .lake/verdict.log 2>&1 || status=$?
  echo "$(basename "$checker"): exit status $status after $((SECONDS - start)) seconds"
  [ "$status" = 0 ] || { tail -n 3 .lake/verdict.log; exit 1; }
done
