#!/bin/sh
# Run from the repository root. Pass a built Lem checkout with bin/lem.
set -eu
lem=$(cd "$1" && pwd)
test "$(git -C "$lem" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
test "$(isabelle version -i)" = 096842708b28
export LEMLIB="$lem/library"
(cd "$LEMLIB" && sha256sum -c - <<'HASHES'
f24f9e77794238ec8c37323348810fdb1c5e6aa87a9131e8f5912320af7e35db  bool.lem
5a0f9abe297be8ea1b7922014cacba9754ea9d7e32e3347d208be671e7bc6c79  basic_classes.lem
fe6161fbc2c10a93e14a6cc2fd88270fd491cd95a17d743cb746bbdd2df19ad3  tuple.lem
HASHES
)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/tests/lem/library/numbers" "$tmp/LEM"
lake build --wfail +Silmaril.Logic.Lem.ToIsabelle.Tuple.Example +Silmaril.Logic.Lem.Library.Numbers.Fields.Defs
lake env lean -DwarningAsError=true -o "$tmp/tests/lem/library/numbers/Logical.olean" tests/lem/library/numbers/Logical.lean
LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true --run tests/lem/isabelle_tuple/Check.lean "$LEMLIB" "$tmp/LEM"
cp tests/lem/isabelle_tuple/Observe.thy "$tmp/LEM/"
cd "$tmp"
for name in bool basic_classes tuple; do
  "$lem/bin/lem" -isa -wl ign -auxiliary_level all -outdir LEM "$LEMLIB/$name.lem"
done
"$lem/bin/lem" -isa -wl ign -auxiliary_level all -outdir LEM LEM/client.lem
echo 'session LEM in LEM = HOL +
  theories Lem_bool Lem_basic_classes Lem_tuple Lem_tupleAuxiliary Client ClientAuxiliary Observe' > ROOT
isabelle build -o quick_and_dirty=false -o skip_proofs=false -d . LEM
isabelle build_log -v -U -T LEM.Observe LEM
