#!/bin/sh
# Run from the repository root with Isabelle2026 on PATH and a built Lem checkout.
set -eu
lem=$(cd "${1:?Pass the path to the pinned Lem checkout}" && pwd)
test "$(git -C "$lem" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
test "$(isabelle version -i)" = 096842708b28
export LEMLIB="$lem/library"
(cd "$LEMLIB" && sha256sum -c - <<'HASHES'
f24f9e77794238ec8c37323348810fdb1c5e6aa87a9131e8f5912320af7e35db  bool.lem
5a0f9abe297be8ea1b7922014cacba9754ea9d7e32e3347d208be671e7bc6c79  basic_classes.lem
HASHES
)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/tests/lem/library/numbers" "$tmp/LEM"
fixture=tests/lem/isabelle_variant
cp "$fixture/grove.lem" "$fixture/client.lem" "$tmp"
cp "$fixture/Inspect.thy" "$tmp/LEM"
lake build --wfail +Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Linked \
  +Silmaril.Logic.Lem.ToIsabelle.Basic.Order +Silmaril.Logic.Lem.ToIsabelle.Equations \
  +Silmaril.Logic.Lem.ToIsabelle.Tuple.Imports +Silmaril.Logic.Lem.Library.Numbers.Fields.Defs
lake env lean -DwarningAsError=true -o "$tmp/tests/lem/library/numbers/Logical.olean" tests/lem/library/numbers/Logical.lean
LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true --run "$fixture/Check.lean" "$LEMLIB" "$tmp"
cd "$tmp"
for name in bool basic_classes; do
  "$lem/bin/lem" -isa -wl ign -outdir LEM "$LEMLIB/$name.lem"
done
"$lem/bin/lem" -isa -wl ign -outdir LEM "$tmp/grove.lem" "$tmp/client.lem"
echo 'session LEM in LEM = HOL +
  theories Inspect' > ROOT
isabelle build -o quick_and_dirty=false -o skip_proofs=false -d . LEM
echo '837ef45bccc1e1f0c4785b48dd7ed3fdfab1e196bb446943fa858f4a9b9dfa97  LEM/terms.txt' | sha256sum -c -
isabelle build_log -v -U -T LEM.Inspect LEM
