#!/usr/bin/env bash
# Run from the repository root with the pinned Lean toolchain and local dependencies.
set -euo pipefail
t=tests/ssa/free-shown
topic=Silmaril.SSA.KrishnaswamiFreeShown.Thms
prior=$(cd "$t" && python3 -B -c 'from check_source import EARLIER; print(" ".join("+"+s for s in EARLIER))')
clients=("$t/Cases.lean" "$t/Clients.lean")
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="$prior $deps"
node tests/ssa/krishnaswami/check_docs.cjs
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/$t"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean=(lake env lean -DautoImplicit=false -DwarningAsError=true)
for client in "${clients[@]}"; do
  "${lean[@]}" -o "$tmp/${client%.lean}.olean" "$client"
done
"${lean[@]}" --run tests/ssa/krishnaswami/ClosureAudit.lean 36 KrishnaswamiFreeShown
python3 -B "$t/check_source.py" --replay "$@"
lake env leanchecker --fresh "$topic"
