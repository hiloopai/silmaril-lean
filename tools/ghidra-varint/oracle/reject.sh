#!/usr/bin/env bash
# Bypass the file hashes on purpose. The unchanged theorem target itself
# must reject edited artifacts. All mutations are in a disposable copy.
set -euo pipefail
cd "$(dirname "$0")/../../.."
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
tools=tools/ghidra-varint/oracle
g=Silmaril/Machine/Ghidra
mkdir -p "$d/$tools" "$d/$g" "$d/Silmaril/Proofs/Machine/Ghidra"
cp lean-toolchain "$d/"
cp "$tools"/{lakefile.toml,lake-manifest.json} "$d/$tools/"
cp -r "$g"/{Oracle,Varint} "$d/$g/"
cp -r Silmaril/Proofs/Machine/Ghidra/Varint "$d/Silmaril/Proofs/Machine/Ghidra/"

build() {
  (cd "$d/$tools" && lake build --wfail +Silmaril.Machine.Ghidra.Oracle.Thms) >"$d/log" 2>&1
}
build || { tail -10 "$d/log"; exit 1; }
reject() {
  local file=$g/$1
  sed "$2" "$file" >"$d/$file"
  if cmp -s "$file" "$d/$file" || build || ! grep -q "^error: .*Oracle/$3.lean:" "$d/log"; then
    echo "Unexpected result for $1 ($2)" >&2
    tail -8 "$d/log" >&2
    exit 1
  fi
  cp "$file" "$d/$file"
}
reject Oracle/Snapshot.lean 's/0xef, 0x07, 0xb8/0xef, 0x08, 0xb8/' Defs
reject Oracle/Snapshot.lean 's/0xc1, 0xef, 0x07, 0xb8/0xc0, 0xef, 0x07, 0xb8/' Defs
reject Oracle/Snapshot.lean '/| 19 =>/s/128/256/g' Run
reject Oracle/Snapshot.lean 's/⟨link, 16/⟨link + 1, 16/g' Run
reject Oracle/Snapshot.lean 's/⟨6, 0, .next/⟨5, 0, .next/' Run
reject Varint/Fixture.lean 's/⟨26, 6, ops11/⟨27, 6, ops11/' Thms
echo 'The theorem build rejected all six edited artifacts.'
