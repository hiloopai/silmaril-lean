#!/usr/bin/env bash
# Replay in disposable projects. No root dependency or toolchain changes.
set -euo pipefail
out=
if (( $# )); then
    if [[ $# != 2 || $1 != --out || -z $2 || -e $2 ]]; then
        echo "Usage: $0 [--out NEW_DIRECTORY]" >&2
        exit 2
    fi
    out=$(realpath -m "$2")
fi
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
candidate=afc39bf533f2790e3b013983824d2e43bd021895
oracle=f006cef5449e872c28e5f3961374860f52446f61
upstream=4888294eb0bd4acba85ba530f57408b356160f05
sha=14ef8954d70222b4b3b241f9db8eea2e601fc5216e1d251fe73c3f142b816934
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset ELAN_TOOLCHAIN LEAN_PATH
for pin in "$candidate" "$oracle"; do
    git cat-file -e "$pin^{commit}" || git fetch --no-tags origin "$pin"
done
echo "Codec $candidate, oracle $oracle, VeIR $upstream"
git diff --exit-code "$candidate" "$oracle" -- \
    Silmaril/Machine/Ghidra/Varint/Codec tools/ghidra-varint/codec/codec.hex
mkdir "$tmp/oracle"
git archive "$oracle" Silmaril/{,Proofs/}Machine/Ghidra/Varint tools/ghidra-varint \
    | tar xf - -C "$tmp/oracle"
(cd "$tmp/oracle/tools/ghidra-varint/codec" && sha256sum -c SHA256SUMS)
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
echo "MLIR SHA-256 $sha"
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
if [[ $(git rev-parse HEAD) != "$upstream" || -n $(git status --porcelain) ]]; then
    echo "Expected a clean VeIR checkout at $upstream" >&2
    exit 1
fi
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
if [[ -n ${VEIR_BIN:-} ]]; then export PATH="$VEIR_BIN:$PATH"; fi
[[ $(lean --version) = *'version 4.35.0-rc4,'* ]]
lake build --wfail +Veir.Input +Veir.Interpreter.Lemmas
veirpath=$(lake env printenv LEAN_PATH)
cd "$tmp/oracle"
python3 -B "$here/stage.py" > "$tmp/Image.lean"
mv "$tmp/Image.lean" Silmaril/Machine/Ghidra/Varint/CodecOracle/Image.lean
cd tools/ghidra-varint
lake build --wfail +Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
mkdir "$tmp/proof"
export LEAN_PATH="$tmp/proof:$PWD/.lake/build/lib/lean:$veirpath"
cd "$tmp/proof"
cp "$tmp/program.mlir" "$tmp/tools/ghidra-varint/backends/codec/veir/CodecRunner.lean" .
ulimit -s 524288
mkdir ShortVeir
cp "$here"/ShortVeir/*.lean ShortVeir/
cp "$here/Inspect.lean" .
build() {
    echo "Checking ShortVeir.$1"
    lean -DwarningAsError=true -o "ShortVeir/$1.olean" "ShortVeir/$1.lean"
}
lean -DwarningAsError=true -o CodecRunner.olean CodecRunner.lean
for m in Shape Reify Emitted Binding Execution Path History Memory Calls; do build "$m"; done
lean -DwarningAsError=true --run Inspect.lean program.mlir > indices
echo "Accepted 260 blocks and 5229 operations. Five round trips and an overlong get passed."
for m in Put1 Put2 Get1 Get2; do
    python3 -B "$here/propose.py" indices "$m" > "ShortVeir/$m.lean"
    build "$m"
done

for m in Plans Representation Defs Replies Programs Thms; do build "$m"; done
python3 -B "$here/negatives.py" > ShortVeir/Mutations.lean
build Mutations
echo "Six verified edits rejected by structural comparison and closed row inequalities."
build Checks
"$(lean --print-prefix)/bin/leanchecker" --fresh ShortVeir.Checks
echo "Fresh kernel replay passed for ShortVeir.Checks"
if [[ -n $out ]]; then
    mkdir "$out"
    cp program.mlir bad-*.mlir indices "$out/"
    cp ShortVeir/{Put1,Put2,Get1,Get2,Mutations}.lean "$out/"
    echo "Retained verified input, test edits, indices and generated proofs in $out"
fi
