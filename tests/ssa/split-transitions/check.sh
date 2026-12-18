#!/usr/bin/env bash
# From the repository root with the pinned toolchain and dependencies installed.
set -euo pipefail
t=tests/ssa/split-transitions
topic=Silmaril.SSA.KrishnaswamiSplitTransitions.Thms
imports=$(PYTHONPATH="$t" python3 -B -c 'from check_transitions import IMPORTS; print(*("+"+s for s in IMPORTS))')
sources=$(PYTHONPATH="$t" python3 -B -c 'from check_transitions import CLIENTS, FIXTURES; print(*FIXTURES, *CLIENTS, sep="\n")')
mapfile -t clients <<<"$sources"
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="$imports $deps"
node tests/ssa/krishnaswami/check_docs.cjs
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean \
  54 KrishnaswamiSplitTransitions KrishnaswamiSplitS3
python3 -u -B "$t/check_transitions.py" "$@"
lake env leanchecker --fresh "$topic"
