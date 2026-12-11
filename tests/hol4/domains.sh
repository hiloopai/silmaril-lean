#!/usr/bin/env bash
# Check generated comparisons and signed casts in HOL4 and linked Standard clients.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
HOL=$(cd "${HOL:?set HOL to the HOL4 checkout}" && pwd)
LEM=$(cd "${LEM:?set LEM to the Lem checkout}" && pwd)
test "$(git -C "$HOL" rev-parse HEAD)" = b92a6db59ff2b41870fb3481adec0323bdb8803f
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
git -C "$LEM" diff --quiet HEAD -- library/{bool,basic_classes,function,maybe,num}.lem
export LEMLIB="$LEM/library"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
cp "$repo"/tests/hol4/{domains.lem,casts.lem,verifyDomainsScript.sml} .
(cd "$LEMLIB" && "$LEM/bin/lem" -hol -wl ign -auxiliary_level none -outdir "$dir" \
   bool.lem basic_classes.lem function.lem maybe.lem num.lem)
"$LEM/bin/lem" -hol domains.lem casts.lem
cat >scripts.sha256 <<'HASH'
bd0c35fea4320e9bb617a543e541da8dcba8ce4e7885c419c0b07adfa39b29bb  castsScript.sml
2d9d2788718a1102a5ea000f496a1ba2080769bf4666297df84738b08fd0f671  domainsScript.sml
b6b304d843aaeb4817d883470aa0c56498790db2757729ecebcb9604dc0eb95a  lem_basic_classesScript.sml
8da6a70f6b685d7bf70b5a2738edc263e78a5af81ca469b603e143e9ecd76640  lem_boolScript.sml
68860aff1eaf73385734974819d7e6c5d9da4ce7aba44f85b5037879a7ea091c  lem_functionScript.sml
f7debef28bedde03b7ba7e24fc867ea4a7557a60c807bbaf6afbf48f078fe037  lem_maybeScript.sml
877072ddee432772cf91b102d4a30f6b894b00f3efeee9c99fdf3ed2ebe671ad  lem_numScript.sml
HASH
sha256sum -c scripts.sha256
# Num saves two recursive definitions under a temporary flag.
# Bind the old API locally in its compilation unit. Retain the original bytes.
mv lem_numScript.sml num.original
{
  echo 'structure Lib = struct open Lib fun with_flag f = HOLFlags.with_bflags [f] end'
  cat num.original
} >lem_numScript.sml
"$HOL/bin/Holmake" -I "$HOL/src/real/analysis" -I "$HOL/src/sort" \
  -I "$HOL/src/integer" -I "$HOL/src/n-bit" -I "$HOL/src/rational" verifyDomainsTheory.uo
tail -n +2 lem_numScript.sml | cmp num.original -
mv num.original lem_numScript.sml
sha256sum --quiet -c scripts.sha256
cd "$repo"
lake build --wfail Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Tests \
  Silmaril.Logic.HOL4.FromLem.Word.Signed.Linked Silmaril.Logic.HOL4.FromLem.Word.Signed.Client.Thms
logical=tests/lem/library/numbers
mkdir -p "$dir/$logical"
lake env lean -DwarningAsError=true -o "$dir/$logical/Logical.olean" "$logical/Logical.lean"
LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true \
  --run tests/hol4/Domains.lean "$dir" "$LEMLIB"
