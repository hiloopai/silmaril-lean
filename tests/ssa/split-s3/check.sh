#!/usr/bin/env bash
# From the repository root with the pinned compiler and dependencies installed.
set -euo pipefail
t=tests/ssa/split-s3
topic=Silmaril.SSA.KrishnaswamiSplitS3.Thms
prior=$(cd "$t" && python3 -B -c 'from check_core import EARLIER; print(" ".join("+"+s for s in EARLIER))')
clients=$(PYTHONPATH="$t" python3 -B -c 'from check_core import CLIENTS, FIXTURES; print(*FIXTURES, *CLIENTS, sep="\n")')
mapfile -t inputs <<<"$clients"
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${inputs[@]}" | sort -u | xargs)
make check CHECK_TARGETS="$prior $deps"
node tests/ssa/krishnaswami/check_docs.cjs
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 8 KrishnaswamiSplitS3
python3 -B "$t/check_core.py" --replay "$@"
lake env leanchecker --fresh "$topic"
