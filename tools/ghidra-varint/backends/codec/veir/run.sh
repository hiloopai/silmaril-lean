#!/usr/bin/env bash
# Use VeIR's own pinned toolchain and manifest without changing root dependencies.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../../.." && pwd)
: "${1:?expected input.json}" "${2:?expected output.jsonl}" "${3:?expected artifact directory}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

python3 -B "$here/emit.py" "$1" > "$3/program.mlir"

pin=4888294eb0bd4acba85ba530f57408b356160f05
veir=${VEIR_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint/veir-$pin}
if [[ -z ${VEIR_DIR:-} && ! -e "$veir" ]]; then
    git init -q "$tmp/veir"
    git -C "$tmp/veir" fetch --depth=1 https://github.com/opencompl/veir "$pin"
    git -C "$tmp/veir" checkout -q --detach "$pin"
    mkdir -p "$(dirname "$veir")"
    mv -T "$tmp/veir" "$veir"
fi
(
    cd "$veir"
    if [[ $(git rev-parse HEAD) != "$pin" || -n $(git status --porcelain) ]]; then
        echo "Expected a clean opencompl/veir checkout at $pin" >&2
        exit 1
    fi
    ELAN_TOOLCHAIN=$(cat lean-toolchain)
    export ELAN_TOOLCHAIN
    if [[ $(lean --version) != *"version 4.35.0-rc4,"* ]]; then
        echo "VeIR requires $(cat lean-toolchain)" >&2
        exit 1
    fi

    src=.lake/ghidra-codec
    dir=Silmaril/Machine/Ghidra/Varint/Codec
    mkdir -p "$src/$dir"
    cp "$repo/$dir/Memory.lean" "$src/$dir/"
    cp "$here"/*.lean "$src/"
    cat lakefile.toml > .lake/ghidra-codec.toml
    cat >> .lake/ghidra-codec.toml <<'EOF'

[[lean_lib]]
name = "CodecAdapter"
srcDir = ".lake/ghidra-codec"
roots = ["CodecRunner", "CodecSound", "Span", "Silmaril.Machine.Ghidra.Varint.Codec.Memory"]

[[lean_exe]]
name = "ghidra-codec"
srcDir = ".lake/ghidra-codec"
root = "CodecReplay"
EOF
    lake -f .lake/ghidra-codec.toml build --wfail +CodecSound +Span ghidra-codec
)
runner="$veir/.lake/build/bin/ghidra-codec"

# Demand an upstream verifier error after deleting the layout guard terminator.
awk '/"cf\.cond_br"/ && !removed++ { next } { print }' "$3/program.mlir" > "$tmp/bad.mlir"
if "$runner" "$1" "$tmp/bad.mlir" > "$tmp/log" 2>&1 ||
   ! grep -q 'Error verifying input program: .*terminator' "$tmp/log"; then
    cat "$tmp/log" >&2
    echo "VeIR did not reject the missing terminator as expected" >&2
    exit 1
fi
echo "VeIR verifier rejected the missing terminator"
"$runner" "$1" "$3/program.mlir" > "$tmp/result.jsonl"
cp "$tmp/result.jsonl" "$2"
