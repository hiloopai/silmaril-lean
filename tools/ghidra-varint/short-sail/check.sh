#!/usr/bin/env bash
# Build only in a fresh temporary tree. Both public parents are immutable inputs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
oracle=f006cef5449e872c28e5f3961374860f52446f61
backend=afc39bf533f2790e3b013983824d2e43bd021895
support_rev=e4745c82fe329f162700020dcd31da6b342473b9
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset LEAN_PATH ELAN_TOOLCHAIN
for rev in "$oracle" "$backend"; do
    git cat-file -e "$rev^{commit}" || git fetch --no-tags origin "$rev"
done
# Both the raw lift and fixed machine code must be byte-for-byte identical.
git diff --exit-code "$oracle" "$backend" -- tools/ghidra-varint/codec/codec.hex \
    Silmaril/Machine/Ghidra/Varint/Codec/Fixture.lean
git archive "$oracle" lean-toolchain tools/ghidra-varint Silmaril/{,Proofs/}Machine/Ghidra/Varint |
    tar xf - -C "$tmp"
git archive "$backend" tools/ghidra-varint/backends Silmaril/{,Proofs/}Machine/Ghidra/Backends \
    Silmaril/SSA/{Sail/Defs,Isotope/{Types/Defs,LambdaSSA/{Defs,Typing/Defs}}}.lean \
    Silmaril/Prelude/DeBruijn{,Typed}.lean | tar xf - -C "$tmp"
export ELAN_TOOLCHAIN=$(cat "$tmp/lean-toolchain")
tools=$tmp/tools/ghidra-varint
(cd "$tools/codec" && sha256sum -c SHA256SUMS)
cd "$tools/backends/codec"
mkdir "$tmp/cases" "$tmp/proof"
lake build --wfail +Silmaril.Machine.Ghidra.Backends.Codec.Checks \
    +Silmaril.Machine.Ghidra.Varint.Codec.Trials +Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
lake env lean -DwarningAsError=true --run Cases.lean "$tmp/cases"
python3 -B sail/emit_codec.py "$tmp/cases/codec.json" "$tmp/cases"
source ../sail/toolchain.sh
support=$tmp/support
git init -q "$support"
git -C "$support" fetch -q --depth=1 https://github.com/rems-project/lean-sail "$support_rev"
git -C "$support" checkout -q --detach "$support_rev"
cd "$tmp/cases"
echo '09ab82a56ea8b74b775a5b1d3745c050f2e7150cc4e455f6890b6a31ff86dbee  model.sail' | sha256sum -c -
sail --warn-error --lean --lean-lib-path "$support" -o Lift model.sail
cd Lift
echo 'a0784641c60c303b0de2ff91bca06c7190bd6ac2ce5ad397dda3fedfa1f68d3e  Lift/Model.lean' | sha256sum -c -
lake update --keep-toolchain
lake build --wfail +Lift.Model
export LEAN_PATH="$tmp/proof:$tools/backends/codec/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
cd "$tmp/proof"
for unit in Dispatch Paths Packing Slices Memory Calls Programs Order Pair Checks; do
    cat "$here/$unit.lean.in" "$tools/monotonicity/Audit.lean.in" > "$unit.lean"
    lean -DwarningAsError=true -o "$unit.olean" "$unit.lean"
done
leanchecker --fresh Checks
echo 'Fresh kernel replay passed.'
source "$here/negative.sh"
