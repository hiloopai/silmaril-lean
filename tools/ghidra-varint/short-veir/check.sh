#!/usr/bin/env bash
# Replay in disposable projects. No root dependency or toolchain changes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
candidate=afc39bf533f2790e3b013983824d2e43bd021895
upstream=4888294eb0bd4acba85ba530f57408b356160f05
sha=14ef8954d70222b4b3b241f9db8eea2e601fc5216e1d251fe73c3f142b816934
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset ELAN_TOOLCHAIN LEAN_PATH
git cat-file -e "$candidate^{commit}" || git fetch --no-tags origin "$candidate"
git archive "$candidate" lean-toolchain tools/ghidra-varint \
    Silmaril/{,Proofs/}Machine/Ghidra \
    Silmaril/SSA/{Sail/Defs,Isotope/{Types/Defs,LambdaSSA/{Defs,Typing/Defs}}}.lean \
    Silmaril/Prelude/DeBruijn{,Typed}.lean | tar xf - -C "$tmp"
(
    cd "$tmp/tools/ghidra-varint/backends/codec"
    export ELAN_TOOLCHAIN=$(cat "$tmp/lean-toolchain")
    lake build --wfail +Silmaril.Machine.Ghidra.Backends.Codec.Defs \
        +Silmaril.Machine.Ghidra.Varint.Codec.Trials
    lake env lean -DwarningAsError=true --run Cases.lean "$tmp"
    python3 -B veir/emit.py "$tmp/codec.json" > "$tmp/program.mlir"
)
echo "$sha  $tmp/program.mlir" | sha256sum -c -

veir=${VEIR_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint/veir-$upstream}
if [[ ! -e "$veir" && -z ${VEIR_DIR:-} ]]; then
    git init -q "$tmp/veir"
    git -C "$tmp/veir" fetch -q --depth=1 https://github.com/opencompl/veir "$upstream"
    git -C "$tmp/veir" checkout -q --detach FETCH_HEAD
    mkdir -p "$(dirname "$veir")"
    mv -T "$tmp/veir" "$veir"
fi
cd "$veir"
[[ $(git rev-parse HEAD) = "$upstream" && -z $(git status --porcelain) ]]
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
if [[ -n ${VEIR_BIN:-} ]]; then export PATH="$VEIR_BIN:$PATH"; fi
[[ $(lean --version) = *'version 4.35.0-rc4,'* ]]
lake build +Veir.Input +Veir.Interpreter.Lemmas
veirpath=$(lake env printenv LEAN_PATH)
cd "$tmp"
export LEAN_PATH="$tmp:$veirpath"
ulimit -s 524288
cp -r "$here/ShortVeir" .
cp "$here/Inspect.lean" .
build() {
    echo "Checking ShortVeir.$1"
    lean -DwarningAsError=true -o "ShortVeir/$1.olean" "ShortVeir/$1.lean"
}
for m in Shape Reify Emitted Execution Path Memory Calls; do build "$m"; done
lean -DwarningAsError=true --run Inspect.lean program.mlir > indices
for m in Put1 Put2 Get1 Get2; do
    python3 -B "$here/propose.py" indices "$m" > "ShortVeir/$m.lean"
    build "$m"
done
