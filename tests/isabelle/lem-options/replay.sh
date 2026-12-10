#!/bin/sh
# Run with Isabelle2026 on PATH. The argument is the root of a Lem checkout.
set -eu
src="${1:?Pass the path to the pinned Lem checkout}/isabelle-lib/LemExtraDefs.thy"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cp "$src" "$(dirname "$0")/OptionWitness.thy" "$dir"
cd "$dir"
echo '4f68b19b097a52caf55209e168c47efe4d928783927264f9f6941a2f9a1c3cdc  LemExtraDefs.thy' | sha256sum -c -
test "$(isabelle version -i)" = 096842708b28
cat >ROOT <<'ROOT'
session NativeOption = HOL +
  sessions "HOL-Combinatorics" "HOL-Library"
  theories LemExtraDefs OptionWitness
ROOT
isabelle build -o quick_and_dirty=false -o skip_proofs=false -D .
isabelle build_log -U -v -T NativeOption.OptionWitness NativeOption
