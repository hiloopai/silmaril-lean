#!/usr/bin/env bash
# Check both pairs of unmodified theory scripts and every emitted claim.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
HOL=$(cd "${HOL:?set HOL to the HOL4 checkout}" && pwd)
LEM=$(cd "${LEM:?set LEM to the Lem checkout}" && pwd)
test "$(git -C "$HOL" rev-parse HEAD)" = b92a6db59ff2b41870fb3481adec0323bdb8803f
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$repo"
lake --wfail lean tests/hol4/Switch.lean -- --deps >/dev/null
lake env lean -DwarningAsError=true --run tests/hol4/Switch.lean "$dir"
cp tests/hol4/{CheckedGoals,verifySwitchScript,verifyWireScript}.sml "$dir"
cd "$dir"
LEMLIB="$LEM/library" "$LEM/bin/lem" -hol -wl ign switch.lem probe.lem
LEMLIB="$LEM/library" "$LEM/bin/lem" -hol -wl ign wire.lem client.lem
sha256sum -c <<'HASH'
7986668be3ef8a6cba6d0b89f426fc550bdf7a9b61a86061e07d97cfccf62f88  switchScript.sml
4f8a4efe1a19e5e1b76177ff473e59fd76fa6defc31e4d6aceb53860c5518f74  probeScript.sml
a386efd54cee06ec7caf574a5851cfe2e7a8ef37c5aac733cf3ada7c295248e8  probeAuxiliaryScript.sml
04fa88614e184650cc510b2ec65a069ea1fb1f5d6a2d2d5ab553025aa8f133e8  wireScript.sml
07c00213b942a2b6f6e4051bdb6efded68791649c20e4e937a7302638aa26401  clientScript.sml
3c7622c62be5033f15969dad6471f8ae5392df44f45f09e7e20977bea9aec4ba  clientAuxiliaryScript.sml
HASH
# The pinned files have only closed term quotations. One spans two lines.
for name in probe client; do
  tr '\n' ' ' < "${name}AuxiliaryScript.sml" |
    awk -F '``' '{ for (i = 2; i < NF; i += 2) print $i }' > "$name.statements"
done
"$HOL/bin/Holmake" --no-cache verifySwitchTheory.uo verifyWireTheory.uo
