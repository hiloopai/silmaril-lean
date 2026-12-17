#!/usr/bin/env bash
# Run from the Silmaril root with the pinned Lean toolchain and dependencies.
set -euo pipefail

t=tests/ssa/liberal-sound
topic=Silmaril.SSA.KrishnaswamiLiberalSound.Thms
prior=Silmaril.SSA.KrishnaswamiUnifForward.Thms
guard=Silmaril.SSA.GuardedLiberalJoin.Detach.Thms
clients=("$t"/{Clients,Forward,Return}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="+$prior $deps"
python3 -B "$t/check_source.py"
node tests/ssa/krishnaswami/check_docs.cjs

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/$t"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean=(lake env lean -DautoImplicit=false -DwarningAsError=true)
awk '/^```lean$/ {code=1; next} /^```$/ {code=0} code' \
  docs/ssa/ssa-v2/krishnaswami-liberal-sound.md > "$tmp/Guide.lean"
"${lean[@]}" "$tmp/Guide.lean"
for file in "${clients[@]}"; do
  "${lean[@]}" -o "$tmp/${file%.lean}.olean" "$file"
  for order in "$prior $topic $guard" "$guard $topic $prior"; do
    # Use a separate environment for each order. Keep additional client dependencies.
    {
      echo module
      for m in $order; do echo "import $m"; done
      sed -E '/^module$/d; /^import Silmaril\.SSA\.(Krishnaswami(LiberalSound|UnifForward)|GuardedLiberalJoin)\./d' "$file"
    } > "$tmp/Order.lean"
    "${lean[@]}" "$tmp/Order.lean"
  done
done
"${lean[@]}" --run tests/ssa/krishnaswami/ClosureAudit.lean 7 KrishnaswamiLiberalSound
"${lean[@]}" --run "$t/Replay.lean"
lake env leanchecker --fresh "$topic"
