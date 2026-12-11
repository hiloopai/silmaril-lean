#!/usr/bin/env bash
# Run from the repository root. The mathematical supplies have no evaluator.
set -euo pipefail
if [[ $# -gt 1 ]]; then echo "usage: $0 [path-to-lem]" >&2; exit 2; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build --wfail +Silmaril.Logic.Lem.Recursion.Source.Standard +Silmaril.Logic.Lem.Recursion.Signed.Examples \
  +Silmaril.Logic.Lem.Recursion.Ranked.Digits +Silmaril.Logic.Lem.Recursion.Ranked.Tests
mkdir -p "$tmp/tests/lem/library/numbers"
lake env lean -DwarningAsError=true -o "$tmp/tests/lem/library/numbers/Logical.olean" \
  tests/lem/library/numbers/Logical.lean
LEAN_PATH="$tmp:${LEAN_PATH:-}" lake env lean -DwarningAsError=true --run tests/lem/recursion/Signed.lean
# Optional replay on the original files from Lem 3802cb0.
if [[ $# -eq 1 ]]; then
  lib="$1/library"
  (cd "$lib" && sha256sum -c - <<'HASHES'
f24f9e77794238ec8c37323348810fdb1c5e6aa87a9131e8f5912320af7e35db  bool.lem
5a0f9abe297be8ea1b7922014cacba9754ea9d7e32e3347d208be671e7bc6c79  basic_classes.lem
68851771fe0e3bf06d3bae64d73da1d69af1ed09753239e428246284df926b22  num.lem
93ef11dbc89df5fb7fec9e598b743b93691179a5c5548c7d6e70fafa758fc04e  list.lem
7c87e3a43dcd07e53c33bc4fe623170a04f5607903892550984e5b56b001293a  string_extra.lem
HASHES
  )
  LEAN_PATH="$tmp:${LEAN_PATH:-}" lake env lean -DwarningAsError=true --run tests/lem/recursion/Digits.lean "$lib"
fi
