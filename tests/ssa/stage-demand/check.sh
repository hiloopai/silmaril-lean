#!/usr/bin/env bash
# Run from the root of the public Silmaril checkout.
set -euo pipefail

here=tests/ssa/stage-demand
clients=(tests/ssa/stage-link/Binding.lean
         tests/ssa/stage-batch/{Heap,Delayed,Threshold}.lean
         "$here/Client.lean")
targets=$(awk '$1 == "import" && $2 ~ /^Silmaril\./ { print "+" $2 }' "${clients[@]}" | sort -u | paste -sd' ' -)
make check CHECK_TARGETS="$targets"
out=.lake/build/lib/lean
for c in "${clients[@]}"; do
  mkdir -p "$out/$(dirname "$c")"
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$out/${c%.lean}.olean" "$c"
done
lake env lean -DautoImplicit=false -DwarningAsError=true "$here/Audit.lean"
lake env leanchecker --fresh 'tests.ssa.«stage-demand».Client'
