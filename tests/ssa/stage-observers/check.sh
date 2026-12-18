#!/usr/bin/env bash
# Run from the root of the public Silmaril checkout.
set -euo pipefail

here=tests/ssa/stage-observers
clients=("$here"/{Erasure,Fork,Lock,Rounds,Singleton,Unbounded,Residual,Replay}.lean)
targets=$(awk '$1 == "import" && $2 ~ /^Silmaril\./ { print "+" $2 }' "${clients[@]}" | sort -u | paste -sd' ' -)
make check CHECK_TARGETS="$targets"
out=.lake/build/lib/lean
mkdir -p "$out/$here"
for c in "${clients[@]}"; do
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$out/${c%.lean}.olean" "$c"
done
lake env lean -DautoImplicit=false -DwarningAsError=true "$here/Audit.lean"
lake env leanchecker --fresh 'tests.ssa.«stage-observers».Replay'
