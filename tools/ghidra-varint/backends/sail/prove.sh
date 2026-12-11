#!/usr/bin/env bash
# Check the public fixture against Sail's freshly generated Lean step function.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${1:?expected the emitted length model.sail}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
source "$here/toolchain.sh"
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
ELAN_TOOLCHAIN=$(cat "$here/../../../../lean-toolchain")
export ELAN_TOOLCHAIN
(cd "$here/.." && lake build --wfail +Silmaril.Machine.Ghidra.Varint.Thms)

prove() (
    work="$tmp/$2"
    mkdir "$work"
    cp "$1" "$work/model.sail"
    cd "$work"
    sail --warn-error --lean --lean-lib-path "$support" -o Lift model.sail
    if [[ $2 == Check ]]; then
        sed 's/r_rdi : bits(64)/r_rdi : bits(8)/' model.sail > narrow.sail
        if sail --no-color --just-check narrow.sail > reject.log 2>&1 ||
           ! grep -q 'Failed to prove constraint: 8 == 64' reject.log; then
            cat reject.log >&2
            echo 'Missing Sail type error for narrow RDI' >&2
            exit 1
        fi
        echo 'Sail rejected the narrowed RDI declaration'
    fi
    cd Lift
    lake update --keep-toolchain
    lake build --wfail +Lift.Model
    # The upstream generator emits legacy Lean files. Assemble a compatible
    # proof driver only here, in the temporary project.
    printf 'import %s\n' Silmaril.Machine.Ghidra.Varint.Thms Lift.Model Lean > "$2.lean"
    cat "$here/$2.lean.in" >> "$2.lean"
    export LEAN_PATH="$here/../.lake/build/lib/lean:$support/.lake/build/lib/lean:$PWD/.lake/build/lib/lean"
    lean -DwarningAsError=true "$2.lean"
)
prove "$1" Check
if [[ -n ${2:-} ]]; then
    prove "$2" Shift
fi
