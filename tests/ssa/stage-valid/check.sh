#!/usr/bin/env bash
# Run from the repository root. Build the public imports of all the clients.
set -euo pipefail

link=tests/ssa/stage-link
here=tests/ssa/stage-valid
clients=("$link"/{Binding,Suffix}.lean "$here"/{Fork,Feedback,Sound,Liberal,Replay}.lean)
targets=$(awk '$1 == "import" && $2 ~ /^Silmaril\./ { print "+" $2 }' "${clients[@]}" | sort -u | paste -sd' ' -)
make check CHECK_TARGETS="$targets"
out=.lake/build/lib/lean
mkdir -p "$out/$link" "$out/$here"
for c in "${clients[@]}"; do
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$out/${c%.lean}.olean" "$c"
done
lake env lean -DautoImplicit=false -DwarningAsError=true "$here/Audit.lean"
lake env leanchecker --fresh 'tests.ssa.«stage-valid».Replay'
