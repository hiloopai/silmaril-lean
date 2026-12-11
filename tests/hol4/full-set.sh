#!/usr/bin/env bash
# Check manual display 48 verbatim and prove the obstruction in native HOL4.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
HOL=$(cd "${HOL:?set HOL to the HOL4 checkout}" && pwd)
LEM=$(cd "${LEM:?set LEM to the Lem checkout}" && pwd)
test "$(git -C "$HOL" rev-parse HEAD)" = b92a6db59ff2b41870fb3481adec0323bdb8803f
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
sed -n '48,49s/^    //p' "$LEM/doc/manual/typeclasses.md" > display48.lem
LEMLIB="$LEM/library" "$LEM/bin/lem" -hol -wl ign -auxiliary_level none display48.lem
sha256sum -c <<'HASH'
6788afadef835275450b0a378b2c2244f8be7706babd7b44e73daceae8ed66d2  display48.lem
9bd7b940ef3c6c00b08c26654a49776ea58d08b83efa4ca4eb8e23720b81308e  display48Script.sml
HASH
if "$HOL/bin/Holmake" --no-cache display48Theory.uo > result 2>&1; then
  echo 'Unexpected acceptance of manual display 48' >&2
  exit 1
fi
grep -F 'at Datatype.dispatch:' result
grep -F 'holds none of its argument, so there is no fixed point to take: tree' result
cp "$repo"/tests/hol4/{CheckedGoals,verifyFullSetScript}.sml .
"$HOL/bin/Holmake" --no-cache verifyFullSetTheory.uo
