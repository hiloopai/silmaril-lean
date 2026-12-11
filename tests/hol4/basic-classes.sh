#!/usr/bin/env bash
# Optional replay with pinned, built checkouts of Lem and HOL4.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
HOL=$(cd "${HOL:?set HOL to the HOL4 checkout}" && pwd)
LEM=$(cd "${LEM:?set LEM to the Lem checkout}" && pwd)
test "$(git -C "$HOL" rev-parse HEAD)" = b92a6db59ff2b41870fb3481adec0323bdb8803f
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
git -C "$LEM" diff --quiet HEAD -- library/bool.lem library/basic_classes.lem
export LEMLIB="$LEM/library"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
cat >observe.lem <<'LEM'
open import Basic_classes
let equal (x : bool * bool) (y : bool * bool) = x = y
let unequal (x : bool * bool) (y : bool * bool) = x <> y
let samePair (x : bool * bool) (y : bool * bool) = pairEqual x y
val sameFunction : forall 'a 'b. ('a -> 'b) -> ('a -> 'b) -> bool
let sameFunction f g = unsafe_structural_equality f g
assert yes : unsafe_structural_equality ((fun (x : bool) -> x), true) ((fun b -> (fun z -> z) b), true)
assert no : unsafe_structural_equality ((fun (x : bool) -> x), false) ((fun b -> (fun z -> z) b), true)
LEM
cat >dispatch.lem <<'LEM'
open import Basic_classes
val agrees : forall 'a. Eq 'a => 'a -> 'a -> bool
let agrees x y = x = y
val disagrees : forall 'a. Eq 'a => 'a -> 'a -> bool
let disagrees x y = x <> y
LEM
cat >client.lem <<'LEM'
open import Basic_classes Observe
assert composed : sameFunction (fun (b : bool) -> unsafe_structural_equality (b, true) (true, true)) (fun b -> b)
assert different : sameFunction (fun (b : bool) -> unsafe_structural_equality (b, false) (true, true)) (fun b -> b)
LEM
cat >combined.lem <<'LEM'
open import Basic_classes Observe
assert together : equal (unequal (true, false) (false, true), samePair (true, false) (true, false))
                        (true, sameFunction (fun (b : bool) -> b) (fun b -> b))
LEM
"$LEM/bin/lem" -hol observe.lem dispatch.lem client.lem combined.lem
# Generate each assertion suite without the unfinished proof templates.
for file in bool.lem basic_classes.lem; do
  (cd "$LEMLIB" && "$LEM/bin/lem" -hol -outdir "$dir" -auxiliary_level auto "$file")
done
cat >scripts.sha256 <<'HASH'
8da6a70f6b685d7bf70b5a2738edc263e78a5af81ca469b603e143e9ecd76640  lem_boolScript.sml
46bb7648cb87f9082d7b1ee3c3c7790e4ab1ba105a1418372c1e34a306639500  lem_boolAuxiliaryScript.sml
b6b304d843aaeb4817d883470aa0c56498790db2757729ecebcb9604dc0eb95a  lem_basic_classesScript.sml
1d0b9ff18d6d08ee472e967c830297c248517a47faf36ca630405b261ee6776e  lem_basic_classesAuxiliaryScript.sml
d86045ba8245a2991246c3394046ef1968a4f149e9fac721b9bd7a20d70fca6a  observeScript.sml
2df2388f29e4c96246a6bb25cdf5579c6617fc7108b9536c24d776cf9b3cac72  observeAuxiliaryScript.sml
99a23a385139a2b84eccd396af97f489bca2b867438510dc2516cc3511d9d868  dispatchScript.sml
ee55ca3a86e4fe202f75669208ff47fd408046da712ffb39842e49bb4171ce63  clientScript.sml
469ae4c8fc06fb50fd44c3030cd62b522cf18aba90bcee4c2b94b880459db6eb  clientAuxiliaryScript.sml
156f8541a2dfadf2aff0cfcdff81516fca9f7c7c8ead631e1c6b880926674312  combinedScript.sml
db9a8d09e9716be6d970002f1f4d09997291ce3d3c95c8718fa8b0a37082133f  combinedAuxiliaryScript.sml
HASH
sha256sum -c scripts.sha256

# Reuse the shared field format. Supply a test lemLib without editing the generated files.
{
  echo 'structure reader = struct open HolKernel Parse boolLib bossLib'
  # Keep the pure bindings, including "val expr". Stop before opening the output file.
  awk '/^val out = TextIO.openOut / { found = 1; exit }
       { print }
       END { if (!found) exit 1 }' "$repo/tests/lem/emitted/observe.sml"
  echo end
} >reader.sml
cp "$repo/tests/hol4/lemLib.sml" "$repo/tests/hol4/verifyScript.sml" .
"$HOL/bin/Holmake" -I "$HOL/src/sort" verifyTheory.uo lem_boolAuxiliaryTheory.uo lem_basic_classesAuxiliaryTheory.uo
sha256sum --quiet -c scripts.sha256
(
  cd "$repo"
  lake build --wfail Silmaril.Logic.HOL4.Definition.Parallel.Tests \
    Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Tests \
    Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Examples
  logical=tests/lem/library/numbers
  mkdir -p "$dir/$logical"
  lake env lean -DwarningAsError=true -o "$dir/$logical/Logical.olean" "$logical/Logical.lean"
  LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true \
    --run tests/hol4/Readback.lean "$dir" "$LEMLIB"
)

reject() {
  printf 'open import Basic_classes\nlet test (x : bool) = %s\n' "$1" >reject.lem
  if "$LEM/bin/lem" -hol reject.lem >reject.log 2>&1; then
    echo "unexpected HOL acceptance of $1" >&2
    exit 1
  fi
  grep -Fq "$2" reject.log
}
for fn in defaultCompare defaultLess defaultLessEq defaultGreater defaultGreaterEq; do
  reject "$fn x x" "'Basic_classes.$fn' is explicitly declared undefined for target hol"
done
reject "pairEqualBy unsafe_structural_equality unsafe_structural_equality (x,x) (x,x)" \
       "unbound variable for targets {hol}: pairEqualBy"
echo 'Verified class dispatch, ordering and five native client claims. Rejected five undefined operations and one unavailable operation.'
