#!/usr/bin/env bash
# Replay the kernel on the compiler explorer's evidence modules with the toolchain's `leanchecker`
# (`make compiler-explorer-check` runs it). Each named module's own declarations are re-added to an
# environment, through the kernel, on top of its imports as loaded from their .olean files; the
# imports are not replayed (`--fresh`, the whole closure with Mathlib, is not run). It is the same
# kernel as `lake build`, run again on the stored declarations, not an independent implementation.
set -euo pipefail
# check.sh starts us asynchronously. Bash cannot trap an inherited ignored
# SIGINT, so restore its default disposition before entering the script.
if [[ $(trap -p INT) == "trap -- '' SIGINT" ]]; then
  [[ ${1-} != --reset-int ]] || exit 1
  exec python3 -I -c 'import os, signal, sys
signal.signal(signal.SIGINT, signal.SIG_DFL)
os.execv(sys.argv[1], sys.argv[1:])' "$BASH" "$0" --reset-int
fi
cd "$(dirname "$0")/../.."
LAKE="${LAKE:-lake}"
driver="tools/compiler-explorer/Replay.lean"
export LEAN_NUM_THREADS=1
modules=(
  CompilesToExamples.Explorer.C2C.OperandRuns
  CompilesToExamples.Explorer.C2C.SumRuns
  CompilesToExamples.Explorer.C2C.DoubleRun
  CompilesToExamples.Explorer.C2C.Elaborates
  CompilesToExamples.Explorer.C2C.Runs
  CompilesToExamples.Explorer.C2C.RunArgs
  CompilesToExamples.Straight.Proofs.Elaborates
  CompilesToExamples.Branch.Proofs.Elaborates
  Silmaril.Proofs.Compiler.CompilesTo.Sim.Compose
  Silmaril.Proofs.Compiler.Explorer.Basic
  Silmaril.Proofs.Compiler.Explorer.Det
  Silmaril.Compiler.Explorer.Decompiled.Thms
  Silmaril.Proofs.Project.Shapes.CompilesTo.Explorer
  CompilesToExamples.Explorer.Builds
  CompilesToExamples.Explorer.Code
  CompilesToExamples.Explorer.Decompiled
  CompilesToExamples.Explorer.Rows
  Silmaril.Proofs.Project.Shapes.CompilesTo.Translate
  Silmaril.Project.Shapes.C.Additive.Thms
  Silmaril.Proofs.Compiler.Explorer.Text
  Silmaril.Compiler.Explorer.Text.Thms
  CompilesToExamples.Explorer.TypeError
  Silmaril.Proofs.Compiler.C.Compact
  Silmaril.Proofs.Compiler.C.CompactBody
  Silmaril.Compiler.C.Compact.Thms
  CompilesToExamples.Explorer.Compact.Checks
  CompilesToExamples.Explorer.Compact.Core
  CompilesToExamples.CompactLayout.Checks
)
# Each replay has its own environment. Bound concurrent processes to avoid multiplying
# Mathlib import memory by the host CPU count; keep a serial mode for small hosts.
jobs="${LEAN_REPLAY_JOBS:-4}"
if ! [[ "$jobs" =~ ^[1-9][0-9]*$ ]]; then
  echo "LEAN_REPLAY_JOBS must be a positive integer" >&2
  exit 1
fi
# Run the scheduler inside Lake, without serializing its environment.
# FD 3 preserves worker stdout; FD 4 is private to the scheduler and
# launcher, so ordinary output cannot impersonate a completion marker.
unset SILMARIL_REPLAY_MODULE SILMARIL_REPLAY_TARGETS
discovery_start=$SECONDS
limit=1200
exec 3>&1
set -m
coproc batch {
  set +m
  (
    trap 'echo returned >&4' EXIT
    "$LAKE" env "${PYTHON:-python3}" -I - "$limit" "$jobs" "$driver" "${modules[@]}" >&2 <<'PYTHON'
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
import subprocess
import sys
import time

_, limit, jobs, driver, *targets = sys.argv
os.environ.pop("SILMARIL_REPLAY_MODULE", None)
os.environ.pop("SILMARIL_REPLAY_TARGETS", None)
os.environ["LEAN_NUM_THREADS"] = "1"
cmd = ["lean", "-DwarningAsError=true", driver]
# The caller bounds setup and discovery together, including Lake startup.
discovery = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           env={**os.environ, "SILMARIL_REPLAY_TARGETS": " ".join(targets)})
if discovery.returncode:
    sys.exit(discovery.returncode if discovery.returncode > 0 else 128 - discovery.returncode)
selected = os.fsdecode(discovery.stdout).rstrip("\n")
if not selected:
    sys.exit("kernel replay selected no modules")
os.write(4, b"discovered\n")


def rank(module):
    # Each target precedes its descendants. Stable sort preserves discovery
    # order among descendants and unlisted modules.
    for index, target in enumerate(targets):
        if module == target or module.startswith(target + "."):
            return index, module != target
    return len(targets), False


def collect(proc, module, start):
    try:
        status = proc.wait(timeout=int(limit))
    except subprocess.TimeoutExpired:
        proc.kill()
        proc.wait()
        return False
    if status == 0:
        seconds = int(time.time()) - start
        os.write(3, os.fsencode(f"kernel replay {module}: {seconds} s\n"))
    return status == 0


# Launch in order. Only the waits are concurrent; take the next module
# as soon as any slot is free and collect every result, even after a failure.
pending = set()
passed = True
with ThreadPoolExecutor(max_workers=int(jobs)) as pool:
    for module in sorted(selected.split("\n"), key=rank):
        if len(pending) == int(jobs):
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for result in done:
                passed &= result.result()
        os.write(4, b"working\n")
        start = int(time.time())
        proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=3,
                                env={**os.environ, "SILMARIL_REPLAY_MODULE": module})
        pending.add(pool.submit(collect, proc, module, start))
    for result in pending:
        passed &= result.result()
if not passed:
    sys.exit(1)
os.write(4, b"passed\n")
PYTHON
  ) 4>&1 &
  job=$!
  exec >&-
  # EOF on the caller's pipe means cancellation, even after SIGKILL.
  # Job control gave this coprocess its own process group.
  read -r _ || kill -KILL -- "-$BASHPID"
  wait "$job"
}
pid=$!
set +m
trap 'kill -KILL -- "-$pid" 2>/dev/null || :; wait "$pid" 2>/dev/null || :' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
# Bound setup and discovery together. Between launches allow the worker
# deadline plus time to collect its status and launch the next.
progress() { read -r -t "$1" state <&"${batch[0]}" || exit 124; }
verdict=incomplete
progress "$limit"
discovery_end=$SECONDS
if [[ $state == discovered ]]; then
  progress "$limit"
elif [[ $state != returned ]]; then
  exit 1
fi
while [[ $state == working ]]; do
  progress $((limit + 10))
  verdict=$state
done
if [[ $verdict == passed ]]; then progress "$limit"; fi
[[ $state == returned ]] || exit 1
echo join >&"${batch[1]}"
wait "$pid"
if [[ $verdict != passed ]]; then
  echo "incomplete kernel replay" >&2
  exit 1
fi
trap - EXIT
replay_end=$SECONDS
(printf '\nexplorer-replay discovery_s=%d workers_s=%d\n' \
  "$((discovery_end-discovery_start))" "$((replay_end-discovery_end))" >&2) || :
