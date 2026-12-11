#!/usr/bin/env bash
# Use one backend revision per temporary source tree. No checkout or merge.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
base=4262be912ce4c6f6bc2f304336d1e064a61127b7
case "${1:-}" in
    cfg-length|sail) pin=fcb93b6147203a248058bb645f11bc5ff7d69a22 ;;
    cfg-codec)       pin=afc39bf533f2790e3b013983824d2e43bd021895 ;;
    veir)            pin=3cc6b13ad286e47de9a1a1b93042807a5a9ee5e8 ;;
    *) echo "Usage: $0 {cfg-length|cfg-codec|sail|veir}" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset LEAN_PATH ELAN_TOOLCHAIN
for rev in "$base" "$pin"; do
    git cat-file -e "$rev^{commit}" || git fetch --no-tags origin "$rev"
done
echo "Base $base, backend $pin"
git archive "$base" lean-toolchain tools/ghidra-varint Silmaril/{,Proofs/}Machine/Ghidra/Varint |
    tar xf - -C "$tmp"
git archive "$pin" tools/ghidra-varint/backends Silmaril/{,Proofs/}Machine/Ghidra/Backends \
    Silmaril/SSA/{Sail/Defs,Isotope/{Types/Defs,LambdaSSA/{Defs,Typing/Defs}}}.lean \
    Silmaril/Prelude/DeBruijn{,Typed}.lean | tar xf - -C "$tmp"
for dir in Silmaril/{,Proofs/}Machine/Ghidra/Varint; do
    cp -r "$dir/Monotonicity" "$tmp/$dir/"
done
backend=$tmp/tools/ghidra-varint/backends
cd "$backend"
export ELAN_TOOLCHAIN=$(cat "$tmp/lean-toolchain")
mod=Silmaril.Machine.Ghidra.Varint.Monotonicity
mkdir "$tmp/proof"

# The compiler and checker see exactly the same module path and toolchain.
replay() {
    local name=$1 dir=$tmp/proof
    cat "$here/Audit.lean.in" >> "$dir/$name.lean"
    export LEAN_PATH="$dir:$LEAN_PATH"
    lean -DwarningAsError=true -R "$dir" -o "$dir/$name.olean" "$dir/$name.lean"
    "$(lean --print-prefix)/bin/leanchecker" --fresh "$name"
    echo "Fresh replay passed for $name"
}

case "$1" in
    cfg-length|cfg-codec)
        name=CFGLength
        if [[ $1 == cfg-codec ]]; then cd codec; name=CFGCodec; fi
        ./check.py --lean-only
        lake build --wfail "+$mod.Thms"
        cp "$here/$name.lean" "$tmp/proof/"
        LEAN_PATH=$(lake env printenv LEAN_PATH)
        replay "$name"
        ;;
    sail)
        ./check.py --lean-only --out "$tmp/cases"
        lake build --wfail "+$mod.Thms"
        python3 -B sail/emit.py "$tmp/cases/length.json" "$tmp/cases"
        hash=249eb6fa905a1d72c6be1c19209888a988ffcd34ed20ef360ea5a8e3e2823b35
        echo "$hash  $tmp/cases/model.sail" | sha256sum -c -
        source sail/toolchain.sh
        support=$tmp/support
        git init -q "$support"
        git -C "$support" fetch -q --depth=1 https://github.com/rems-project/lean-sail \
            e4745c82fe329f162700020dcd31da6b342473b9
        git -C "$support" checkout -q --detach FETCH_HEAD
        cd "$tmp/cases"
        sail --warn-error --lean --lean-lib-path "$support" -o Lift model.sail
        cd Lift
        lake update --keep-toolchain
        lake build --wfail +Lift.Model
        {
            printf 'import %s\n' "$mod.Thms" Lift.Model Lean
            cat "$backend/sail/Check.lean.in" "$here/SailLength.lean.in"
        } > "$tmp/proof/SailOrder.lean"
        LEAN_PATH="$backend/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
        replay SailOrder
        ;;
    veir)
        # The pinned checker forces fresh reification, verifies context shape,
        # checks the MLIR digest and rejects seven verified graph mutations.
        veir/Length/check.py
        cache=${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint
        veir=${VEIR_DIR:-$cache/veir-4888294eb0bd4acba85ba530f57408b356160f05}
        export ELAN_TOOLCHAIN=$(cat "$veir/lean-toolchain")
        # Build Silmaril sources separately under the VeIR toolchain.
        mkdir ../veir-build
        cp lakefile.toml lake-manifest.json ../veir-build/
        cd ../veir-build
        lake build --wfail "+$mod.Thms" +Silmaril.Machine.Ghidra.Backends.Thms
        cp "$here/VeIRLength.lean" "$tmp/proof/"
        LEAN_PATH="$PWD/.lake/build/lib/lean:$(cd "$veir" && lake env printenv LEAN_PATH)"
        replay VeIRLength
        ;;
esac
