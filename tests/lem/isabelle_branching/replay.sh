#!/bin/sh
# Run from the repository root with Isabelle2026 on PATH.
set -eu
lem=$(cd "${1:?Pass the path to the built Lem checkout}" && pwd)
test "$(git -C "$lem" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
test "$(isabelle version -i)" = 096842708b28
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fixture=tests/lem/isabelle_branching
lake build --wfail +Silmaril.Logic.Lem.Datatype.Positive.Branching.Example
lake env lean -DwarningAsError=true --run "$fixture/Source.lean" "$tmp/canopy.lem"
cp "$fixture/Inspect.thy" "$tmp"
cd "$tmp"
LEMLIB="$lem/library" "$lem/bin/lem" -isa -print_env canopy.lem
sha256sum canopy.lem Canopy.thy CanopyAuxiliary.thy Inspect.thy
echo 'session LemCanopy = HOL + theories Inspect' > ROOT
isabelle build -o quick_and_dirty=false -o skip_proofs=false -d . LemCanopy
isabelle build_log -v -U -T LemCanopy.Inspect LemCanopy
