#!/usr/bin/env bash
# Build the driver and check its proofs under VeIR's own toolchain and manifest.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../.." && pwd)
: "${1:?expected input.json}" "${2:?expected output.jsonl}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

python3 -B "$here/emit.py" "$1" > "$tmp/program.mlir"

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

    # All generated files stay inside the ignored build directory. Keep
    # upstream dependency revisions and FFI settings unchanged.
    src=.lake/ghidra
    for dir in Silmaril/{,Proofs/}Machine/Ghidra/Varint; do
        mkdir -p "$src/$dir"
        cp "$repo/$dir"/*.lean "$src/$dir/"
    done
    cp "$here"/*.lean "$src/"
    cat lakefile.toml > .lake/ghidra.toml
    cat >> .lake/ghidra.toml <<'EOF'

[[lean_lib]]
name = "GhidraAdapter"
srcDir = ".lake/ghidra"
roots = ["Runner", "Sound", "Silmaril.Machine.Ghidra.Varint", "Silmaril.Proofs.Machine.Ghidra.Varint"]

[[lean_exe]]
name = "ghidra-replay"
srcDir = ".lake/ghidra"
root = "Replay"
EOF
    lake -f .lake/ghidra.toml build --wfail +Sound ghidra-replay
)
runner="$veir/.lake/build/bin/ghidra-replay"

# Delete a terminator in otherwise parseable MLIR. Demand a diagnostic
# from the upstream verifier so a parser error or a crash cannot pass.
awk '/"(cf\.(br|cond_br)|func\.return)"/ && !removed++ { next } { print }' \
    "$tmp/program.mlir" > "$tmp/bad.mlir"
if "$runner" "$1" "$tmp/bad.mlir" > "$tmp/log" 2>&1 ||
   ! grep -q 'Error verifying input program: .*terminator' "$tmp/log"; then
    cat "$tmp/log" >&2
    echo "VeIR did not reject the missing terminator as expected" >&2
    exit 1
fi
echo "VeIR verifier rejected the missing terminator"
"$runner" "$1" "$tmp/program.mlir" > "$tmp/result.jsonl"
cp "$tmp/result.jsonl" "$2"
if [[ -n ${3:-} ]]; then
    cp "$tmp/program.mlir" "$3/"
fi
