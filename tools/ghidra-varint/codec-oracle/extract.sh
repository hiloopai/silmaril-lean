#!/usr/bin/env bash
# Run after build.sh, with pycparser 3.0 installed for python3.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(realpath "${1:?expected the build.sh output directory}")
case "$work/" in "$root/"*) echo "Use an external directory" >&2; exit 2;; esac
cd "$root"
pin=4bdb186908d2bbca526f429e9b798ff166cca0b0
stage=$(mktemp -d "$work/replay.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
git archive "$pin" tools/ghidra-varint/oracle | tar xf - -C "$stage"
export PYTHONPATH="$stage/tools/ghidra-varint/oracle"
python3 -B "$here/derive.py" "$work/build/model" "$stage"
python3 -B "$here/test.py" "$work/build/model/codec" "$stage"
cmp "$stage/Snapshot.lean" Silmaril/Machine/Ghidra/Varint/CodecOracle/Snapshot.lean
python3 -B "$here/certificate.py" "$stage"
cd tools/ghidra-varint
lake build --wfail +Silmaril.Machine.Ghidra.Varint.CodecOracle.Snapshot
if lake env lean -DwarningAsError=true -R "$stage" "$stage/Negative.lean" >"$stage/negative.log" 2>&1 ||
    ! grep -Fq 'Tactic `rfl` failed' "$stage/negative.log" ||
    ! grep -Fq 'tabulate put1 1 1' "$stage/negative.log"; then
    echo 'Expected rejection of the shifted column' >&2
    exit 1
fi
echo 'Shifted column rejected'
lake env lean -DwarningAsError=true --tstack=400000 -R "$stage" \
    -o "$stage/Certificate.olean" "$stage/Certificate.lean"
LEAN_PATH="$stage" lake env leanchecker --fresh Certificate
echo 'Fresh replay of the full oracle columns passed'
