#!/usr/bin/env bash
# Run from the project root. Optional arguments go to the source comparison.
set -euo pipefail

m=Silmaril.SSA.KrishnaswamiStageInvariant.Thms
t=tests/ssa/stage-invariant
clients=(tests/ssa/lazy-back-start/Examples.lean
         tests/ssa/unif-forward/{Clients,History,Examples}.lean
         tests/ssa/forward-s4/{Clients,Labels}.lean
         tests/ssa/forward-chain/{Clients,Examples,Takes}.lean
         tests/ssa/forward-guard/{Clients,Return,Probes}.lean
         tests/ssa/free-shown/{Cases,Clients}.lean
         tests/ssa/forward-step/{Clients,Return}.lean
         tests/ssa/forward-heap/{Clients,Return}.lean
         "$t"/{Clients,Probe,Opaque,Cell,Join}.lean)

deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
earlier=Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwdStart.Thms
make check CHECK_TARGETS="+$m +$earlier +Silmaril.SSA.KrishnaswamiForwardHeap.Thms $deps"
node tests/ssa/krishnaswami/check_docs.cjs
python3 -B "$t/check_source.py" "$@"

lean=(lake env lean -DautoImplicit=false -DwarningAsError=true)
"${lean[@]}" --run tests/ssa/krishnaswami/ClosureAudit.lean 2 KrishnaswamiStageInvariant
lake env leanchecker --fresh "$m"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
awk '/^```lean$/ {code=1; next} /^```$/ {code=0} code' \
  docs/ssa/ssa-v2/krishnaswami-stage-invariant.md > "$tmp/Guide.lean"
"${lean[@]}" "$tmp/Guide.lean"
for f in "${clients[@]}"; do
  mkdir -p "$tmp/$(dirname "$f")"
  "${lean[@]}" -o "$tmp/${f%.lean}.olean" "$f"
done
"${lean[@]}" --run tests/ssa/forward-s4/Replay.lean +KrishnaswamiStageInvariant \
  +KrishnaswamiForwardChain +KrishnaswamiForwardGuard Silmaril.SSA.KrishnaswamiForwardHeap.Thms \
  tests.ssa.«forward-chain».{Clients,Examples,Takes} tests.ssa.«forward-guard».{Clients,Return,Probes} \
  tests.ssa.«free-shown».{Cases,Clients} tests.ssa.«forward-step».{Clients,Return} \
  tests.ssa.«forward-heap».{Clients,Return} tests.ssa.«stage-invariant».{Clients,Probe,Opaque,Cell,Join}
