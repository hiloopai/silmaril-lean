#!/usr/bin/env bash
# Run from the repository root.
set -euo pipefail

link=tests/ssa/stage-link
valid=tests/ssa/stage-valid
here=tests/ssa/stage-reader
clients=("$link"/{Hidden,Binding,Suffix,Boundary,Replay}.lean
         "$valid"/{Fork,Feedback,Sound}.lean
         "$here"/{Loop,Feedback,Children,Comparison,Replay}.lean)
targets=$(awk '$1 == "import" && $2 ~ /^Silmaril\./ { print "+" $2 }' "${clients[@]}" | sort -u | paste -sd' ' -)
make check CHECK_TARGETS="$targets"
out=.lake/build/lib/lean
mkdir -p "$out/$link" "$out/$valid" "$out/$here"
for c in "${clients[@]}"; do
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$out/${c%.lean}.olean" "$c"
done
lake env lean -DautoImplicit=false -DwarningAsError=true "$here/Audit.lean"
lake env leanchecker --fresh 'tests.ssa.«stage-reader».Replay'
