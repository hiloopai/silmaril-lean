#!/usr/bin/env bash
# Replay the unmodified simultaneous datatype and its polymorphic clients.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
HOL=$(cd "${HOL:?set HOL to the HOL4 checkout}" && pwd)
LEM=$(cd "${LEM:?set LEM to the Lem checkout}" && pwd)
test "$(git -C "$HOL" rev-parse HEAD)" = b92a6db59ff2b41870fb3481adec0323bdb8803f
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
git -C "$LEM" diff --quiet HEAD -- library/{bool,basic_classes}.lem
export LEMLIB="$LEM/library"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
cp "$repo"/tests/lem/isabelle_variant/{grove,client}.lem .
cp "$repo"/tests/hol4/{CheckedGoals,verifyGroveScript}.sml .
(cd "$LEMLIB" && "$LEM/bin/lem" -hol -wl ign -auxiliary_level none -outdir "$dir" bool.lem basic_classes.lem)
"$LEM/bin/lem" -hol -auxiliary_level none grove.lem client.lem
sha256sum -c <<'HASH'
8da6a70f6b685d7bf70b5a2738edc263e78a5af81ca469b603e143e9ecd76640  lem_boolScript.sml
b6b304d843aaeb4817d883470aa0c56498790db2757729ecebcb9604dc0eb95a  lem_basic_classesScript.sml
2ea578affc81b05b9423d5bce60ceaab938090cfcf91f05865834d33d7ecd5b0  groveScript.sml
69732b910d93b10c616a8c2c1f8b5bdedc8ea928b2e39f3e37f7a233d975926c  clientScript.sml
HASH
"$HOL/bin/Holmake" -I "$HOL/src/sort" verifyGroveTheory.uo
cd "$repo"
lake build --wfail Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Tests \
  Silmaril.Logic.HOL4.FromLem.Family.Definition Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Defs \
  Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Defs
logical=tests/lem/library/numbers
mkdir -p "$dir/$logical"
lake env lean -DwarningAsError=true -o "$dir/$logical/Logical.olean" "$logical/Logical.lean"
LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true --run tests/hol4/Grove.lean "$LEMLIB" "$dir"
