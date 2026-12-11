#!/bin/sh
# Run from the repository root with Isabelle2026 on PATH and a built Lem checkout.
set -eu
lem=$(cd "${1:?Pass the path to the pinned Lem checkout}" && pwd)
test "$(git -C "$lem" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
test "$(isabelle version -i)" = 096842708b28
export LEMLIB="$lem/library"
(cd "$lem" && echo 'dc4a5f423febacaa9a1c6a2c9121131593aac7e3a0a56ec5f11e0b16e7dd0268  tests/backends/coq_test.lem' | sha256sum -c -)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fixture=tests/lem/isabelle_indexed
mkdir -p "$tmp/ground/LEM"
sed -n '54,59p' "$lem/tests/backends/coq_test.lem" > "$tmp/imported.lem"
cp "$fixture/Inspect.thy" "$tmp/ground/LEM"
lake build --wfail +Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Readback \
  +Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Matches \
  +Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Refusals \
  +Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Instances \
  +Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Equivalence
lake env lean -DwarningAsError=true --run "$fixture/Check.lean" "$tmp"
cd "$tmp"

build() {
  printf 'session LEM in LEM = HOL +\n  theories %s\n' "$1" > ROOT
  isabelle build -o quick_and_dirty=false -o skip_proofs=false -d . LEM
}

reject() (
  file=$1 theory=$2 diagnostic=$3
  shift 3
  mkdir -p "$file/LEM"
  "$lem/bin/lem" -isa -wl ign -outdir "$file/LEM" "$file.lem" "$@"
  cd "$file"
  if build "$theory" > result 2>&1; then
    echo "Unexpected acceptance of $file" >&2
    exit 1
  fi
  grep -F "$diagnostic" result || { cat result >&2; exit 1; }
)

reject vine 'Garden Graft' 'Malformed command syntax' client.lem garden.lem sprout.lem graft.lem
grep -F 'line 10 of "' vine/result | grep -F '/Vine.thy"'
reject grove Grove "Wrong type arguments in recursive type \"'a list branch\" (expected \"'a branch\")"
reject imported Imported 'Mutually recursive types must have the same type parameters'

if "$lem/bin/lem" -isa -wl ign -outdir vine/LEM vine.lem lookup.lem > width.log 2>&1; then
  echo 'Unexpected acceptance of the symbolic-width reader' >&2
  exit 1
fi
grep -F "Constraint ((1 + ''w) + (''a * -1)) = 0 is required by let definition but not implied by val specification" width.log
cmp garden.lem ground/garden.lem
cd ground
"$lem/bin/lem" -isa -wl ign -outdir LEM vine.lem client.lem garden.lem sprout.lem layers.lem graft.lem
build Inspect
echo 'bcddb1a78acd7e97faae40665fbbfac90014f07f74edf7af95ddd6f6e3d13ac3  LEM/terms.txt' | sha256sum -c -
isabelle build_log -v -U -T LEM.Inspect LEM
