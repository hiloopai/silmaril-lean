#!/usr/bin/env bash
# Compare the two unmodified theory scripts and every emitted claim of the Lean example.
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
cp tests/hol4/{CheckedGoals,verifySwitchScript}.sml "$dir"
cd "$dir"
LEMLIB="$LEM/library" "$LEM/bin/lem" -hol -wl ign switch.lem probe.lem
sha256sum -c <<'HASH'
7986668be3ef8a6cba6d0b89f426fc550bdf7a9b61a86061e07d97cfccf62f88  switchScript.sml
4f8a4efe1a19e5e1b76177ff473e59fd76fa6defc31e4d6aceb53860c5518f74  probeScript.sml
a386efd54cee06ec7caf574a5851cfe2e7a8ef37c5aac733cf3ada7c295248e8  probeAuxiliaryScript.sml
HASH
# Each of the four quotations occupies one line in this pinned file.
awk -F '``' 'NF == 3 { print $2 }' probeAuxiliaryScript.sml > statements
"$HOL/bin/Holmake" --no-cache verifySwitchTheory.uo
