#!/bin/bash
set -euo pipefail
here=$PWD
cd "$(dirname "$0")/.."
root=$PWD
doppio=$root/deps/doppio/checker/bin/doppio
export PATH="$HOME/.elan/bin:$PATH"

if [ -z "${X86_RUN:-}" ]; then
  copy=$root/.lake/x86-run-patched
  X86_RUN=$copy/x86-run/.lake/build/bin/x86-run
  if [ ! -d "$copy" ]; then
    rm -rf "$copy.new" && mkdir -p "$copy.new"
    tar -C deps/rattle-x86/ -c --exclude=.lake . | tar -C "$copy.new" -x
    patch -s -R -p1 -d "$copy.new" < harness/rattle-lean-4.37.patch
    patch -s -p1 -d "$copy.new" < harness/x86-run-long-reads.patch
    mv "$copy.new" "$copy"
  fi
  [ -x "$X86_RUN" ] || (cd "$copy/x86-run" && lake build x86-run) >&2
fi

files=()
if [ $# -gt 0 ]; then for f; do files+=("$(cd "$here" && realpath "$f")"); done
else files=("$root"/harness/inputs/*.ndjson); fi

python3 -I - "$X86_RUN" "$doppio" "${WORK_GIB:-14}" "${JOBS:-1}" "$root/harness/inputs" "${files[@]}" <<'PY'
import concurrent.futures, os, re, subprocess, sys, tempfile, time
runner, doppio, gib, jobs, inputs, *files = sys.argv[1:]
WANTED = {"empty": 0, "imp": 0, "two": 0, "addZero": 0, "three": 1, "cut": 1}

def run(command):
    """Status, output, errors, seconds, and the peak memory in MB of the largest process."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.time()
        p = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=out, stderr=err)
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        seconds = time.time() - start
        out.seek(0), err.seek(0)
        return p.returncode, out.read(), err.read(), seconds, usage.ru_maxrss // 1024

def both(f):
    command = [doppio, f, "--work-gib", gib]
    return f, run(command), run([runner, "--count", *command])

print("%-24s %9s %6s %6s %6s %12s %8s %6s" % ("input", "bytes", "native", "model", "equal", "steps", "seconds", "MB"))
good = True
with concurrent.futures.ThreadPoolExecutor(int(jobs)) as pool:
    for f, native, model in pool.map(both, files):
        steps = re.search(rb"^x86-run: (\d+) steps\n", model[2], re.M)
        errors = model[2].replace(steps[0], b"") if steps else model[2]
        same = native[:3] == (model[0], model[1], errors)
        name, folder = os.path.basename(f), os.path.dirname(f)
        wanted = WANTED.get(name.split(".")[0], native[0]) if folder == inputs else native[0]
        good &= same and native[0] == wanted
        print("%-24s %9d %6d %6d %6s %12s %8.1f %6d" % (name, os.path.getsize(f), native[0], model[0],
              "yes" if same else "NO", steps[1].decode() if steps else "-", model[3], model[4]), flush=True)
        if native[0] != wanted: print("  wanted status %d" % wanted)
        if not same: print("  native:", native[1:3], "\n  model: ", model[1:3])
sys.exit(0 if good else 1)
PY
