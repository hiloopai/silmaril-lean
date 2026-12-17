#!/usr/bin/env bash
# Run from the Silmaril root. Optional arguments go to the source comparison.
set -euo pipefail

m=Silmaril.SSA.KrishnaswamiForwardStep.Thms
t=tests/ssa/forward-step
clients=(tests/ssa/lazy-back-start/Examples.lean
         tests/ssa/unif-forward/{Clients,History,Examples}.lean
         tests/ssa/forward-s4/{Clients,Labels}.lean
         tests/ssa/forward-chain/Clients.lean
         tests/ssa/forward-guard/{Clients,Probes,Return}.lean
         tests/ssa/free-shown/{Cases,Clients}.lean
         "$t"/{Clients,Return}.lean)

deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
earlier=Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwdStart.Thms
make check CHECK_TARGETS="+$m +$earlier +Silmaril.SSA.KrishnaswamiFreeShown.Thms $deps"
node tests/ssa/krishnaswami/check_docs.cjs
python3 -B "$t/check_source.py" "$@"

lean=(lake env lean -DautoImplicit=false -DwarningAsError=true)
"${lean[@]}" --run tests/ssa/krishnaswami/ClosureAudit.lean 21 KrishnaswamiForwardStep
lake env leanchecker --fresh "$m"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
awk '/^```lean$/ {code=1; next} /^```$/ {code=0} code' \
  docs/ssa/ssa-v2/krishnaswami-forward-step.md > "$tmp/Guide.lean"
"${lean[@]}" "$tmp/Guide.lean"
for f in "${clients[@]}"; do
  mkdir -p "$tmp/$(dirname "$f")"
  "${lean[@]}" -o "$tmp/${f%.lean}.olean" "$f"
done
"${lean[@]}" --run tests/ssa/forward-s4/Replay.lean +KrishnaswamiForwardStep \
  Silmaril.SSA.KrishnaswamiFreeShown.Thms tests.ssa.«forward-step».{Clients,Return} \
  tests.ssa.«free-shown».{Cases,Clients} tests.ssa.«forward-chain».Clients \
  tests.ssa.«forward-guard».{Clients,Probes,Return}
