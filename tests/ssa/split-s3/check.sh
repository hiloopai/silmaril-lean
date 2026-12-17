#!/usr/bin/env bash
# From the repository root with the pinned compiler and dependencies installed.
set -euo pipefail
t=tests/ssa/split-s3
topic=Silmaril.SSA.KrishnaswamiSplitS3.Thms
prior=$(cd "$t" && python3 -B -c 'from check_core import EARLIER; print(" ".join("+"+s for s in EARLIER))')
clients=(tests/ssa/{lazy-back-start/Examples,unif-forward/History,unif-forward/Examples,forward-guard/Return}.lean
         "$t/Clients.lean" "$t/Cases.lean")
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" tests/ssa/free-shown/Clients.lean | sort -u | xargs)
make check CHECK_TARGETS="$prior $deps"
node tests/ssa/krishnaswami/check_docs.cjs
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean=(lake env lean -DautoImplicit=false -DwarningAsError=true)
for client in "${clients[@]}"; do
  mkdir -p "$tmp/$(dirname "$client")"
  "${lean[@]}" -o "$tmp/${client%.lean}.olean" "$client"
done
"${lean[@]}" --run tests/ssa/krishnaswami/ClosureAudit.lean 8 KrishnaswamiSplitS3
python3 -B "$t/check_core.py" --replay "$@"
lake env leanchecker --fresh "$topic"
