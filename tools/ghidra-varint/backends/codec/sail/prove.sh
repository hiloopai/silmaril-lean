#!/usr/bin/env bash
# Check the Sail source saved by run.sh, in an isolated generated project.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${1:?expected directory containing the emitted model.sail}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$1/model.sail" "$tmp/"
source "$here/../../sail/toolchain.sh"

pin=e4745c82fe329f162700020dcd31da6b342473b9
support="$cache/lean-sail-$pin"
if [[ ! -e "$support" ]]; then
    git init -q "$tmp/support"
    git -C "$tmp/support" fetch -q --depth=1 https://github.com/rems-project/lean-sail "$pin"
    git -C "$tmp/support" checkout -q --detach "$pin"
    mv "$tmp/support" "$support"
fi
if [[ $(git -C "$support" rev-parse HEAD) != "$pin" || -n $(git -C "$support" status --porcelain) ]]; then
    echo "Expected a clean lean-sail checkout at $pin" >&2
    exit 1
fi
ELAN_TOOLCHAIN=$(cat "$here/../../../../../lean-toolchain")
export ELAN_TOOLCHAIN
(cd "$here/.." && lake build --wfail +Silmaril.Machine.Ghidra.Varint.Codec.Defs)

cd "$tmp"
sail --warn-error --lean --lean-lib-path "$support" -o Lift model.sail
sed 's/Success : (bits(8)/Success : (bits(32)/' model.sail > wide.sail
if sail --no-color --just-check wide.sail > reject.log 2>&1 ||
   ! grep -q 'Failed to prove constraint: 8 == 32' reject.log; then
    cat reject.log >&2
    echo 'Missing Sail type error for widened load result' >&2
    exit 1
fi
echo 'Sail rejected the widened load result'
cd Lift
lake update --keep-toolchain
lake build --wfail +Lift.Model
# Sail emits legacy Lean imports. Keep the compatible driver in this project.
printf 'import %s\n' Silmaril.Machine.Ghidra.Varint.Codec.Defs Lift.Model Lean > Check.lean
cat "$here/Check.lean.in" >> Check.lean
export LEAN_PATH="$here/../.lake/build/lib/lean:$support/.lake/build/lib/lean:$PWD/.lake/build/lib/lean"
lean -DwarningAsError=true Check.lean
