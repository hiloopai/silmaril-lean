#!/usr/bin/env bash
# Replay the common indexed and ground declarations, unchanged HOL output and typed checks.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
HOL=$(cd "${HOL:?set HOL to the HOL4 checkout}" && pwd)
LEM=$(cd "${LEM:?set LEM to the Lem checkout}" && pwd)
test "$(git -C "$HOL" rev-parse HEAD)" = b92a6db59ff2b41870fb3481adec0323bdb8803f
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
export LEMLIB="$LEM/library"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir "$dir/ground"
(cd "$LEM" && echo 'dc4a5f423febacaa9a1c6a2c9121131593aac7e3a0a56ec5f11e0b16e7dd0268  tests/backends/coq_test.lem' | sha256sum -c -)
sed -n '54,59p' "$LEM/tests/backends/coq_test.lem" > "$dir/imported.lem"
cd "$repo"
# Let Lake build the current imports of each driver before passing arguments to Lean.
for driver in tests/lem/isabelle_indexed/Check.lean tests/hol4/{Vine,Equations,Rebind}.lean; do
  lake --wfail lean "$driver" -- --deps >/dev/null
done
lake env lean -DwarningAsError=true --run tests/lem/isabelle_indexed/Check.lean "$dir"
cp tests/hol4/verifyRawScript.sml "$dir/"
cp tests/hol4/{CheckedGoals,verifyVineScript,verifyGraftScript}.sml "$dir/ground/"
cd "$dir"
emit() { "$LEM/bin/lem" -hol -wl ign -auxiliary_level none "$@"; }
for file in vine grove imported; do emit "$file.lem"; done
(cd ground && emit vine.lem client.lem garden.lem sprout.lem)
(cd ground && emit vine.lem layers.lem graft.lem)
sha256sum -c <<'HASH'
0007469bc3988f2b9cca4e801926949265ba4a4ceaea155231f0c54eaf8a3a3d  vineScript.sml
460d37f1a3d663fdd446261ea75b4dac0668271fb9ac89117b7a1c90ed2d8846  groveScript.sml
d69881f136b5c5db73e272a57cfbaa83b25b274c961e533d45f12841f8fb2fc4  importedScript.sml
97dfd8f62a8cb201ee631877fb18fd007d57bf3ec63ecda83bf893a57b7cbb60  ground/vineScript.sml
07ac91908195c58d49652b258495bc3f4e22d00249b33632b59ce85424787941  ground/clientScript.sml
3158a4763d4296690b2a145753b9fa373f30a523c6d258f01861a6ba654e3d1e  ground/gardenScript.sml
7fda737b405722c99872615b4514d584dda6e509ef37d479933ed1c1591093c8  ground/sproutScript.sml
af649d5496d4fe75e38c4285957e0ba41df74800ce505ec111225dccc44adc68  ground/layersScript.sml
c85e905efc50471c5173be38f3b778769af2037588ffe2ee7724c1303ffc7cc4  ground/graftScript.sml
HASH
"$HOL/bin/Holmake" --no-cache verifyRawTheory.uo
if "$HOL/bin/Holmake" --no-cache importedTheory.uo > result 2>&1; then
  echo 'Unexpected acceptance of imported.lem' >&2
  exit 1
fi
grep -F 'importedScript.sml : UnequalLengths' result
(cd ground && "$HOL/bin/Holmake" --no-cache verifyVineTheory.uo verifyGraftTheory.uo)
cd "$repo"
lake env lean -DwarningAsError=true --run tests/hol4/Vine.lean "$dir/ground/vine.fields"
lake env lean -DwarningAsError=true --run tests/hol4/Equations.lean "$dir/ground/equations.fields"
lake env lean -DwarningAsError=true tests/hol4/Rebind.lean
