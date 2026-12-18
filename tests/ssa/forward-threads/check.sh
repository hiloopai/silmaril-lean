#!/usr/bin/env bash
# Run in the Silmaril root with the toolchain and dependencies installed.
set -euo pipefail
t=tests/ssa/forward-threads
root=Silmaril.SSA.KrishnaswamiForwardThreads.Thms
deps=$(PYTHONPATH="$t" python3 -B -c 'from check_source import ORDER; print(" ".join("+"+s for s in ORDER))')
files=$(PYTHONPATH="$t" python3 -B -c 'from check_source import FIXTURES; print(*FIXTURES, sep="\n")')
mapfile -t fixtures <<<"$files"
deps+=" $(awk '/^import Silmaril\./ {print "+" $2}' "${fixtures[@]}" | sort -u | xargs)"
make check CHECK_TARGETS="+$root $deps"
node tests/ssa/krishnaswami/check_docs.cjs
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 73 KrishnaswamiForwardThreads
python3 -B "$t/check_source.py" "$@"
lake env leanchecker --fresh "$root"
