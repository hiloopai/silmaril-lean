#!/usr/bin/env bash
# Run from the repository root. The mathematical supplies have no evaluator.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build --wfail +Silmaril.Logic.Lem.Recursion.Source.Standard +Silmaril.Logic.Lem.Recursion.Signed.Examples
mkdir -p "$tmp/tests/lem/library/numbers"
lake env lean -DwarningAsError=true -o "$tmp/tests/lem/library/numbers/Logical.olean" \
  tests/lem/library/numbers/Logical.lean
LEAN_PATH="$tmp:${LEAN_PATH:-}" lake env lean -DwarningAsError=true --run tests/lem/recursion/Signed.lean
