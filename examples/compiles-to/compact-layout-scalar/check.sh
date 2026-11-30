#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
LAKE="${LAKE:-lake}"
PYTHON="${PYTHON:-python3}"
fixture=examples/compiles-to/compact-layout-scalar
runtime=Silmaril/Project/Shapes/C/Runtime/Defs.lean
elaborator=Silmaril/Project/Shapes/C/Defs.lean

if ! printf '%s  %s\n' \
  e648dc9f0c2d3d53a856b3fc8018088cdd6f76760716cfa2c715cc429371d5fc "$runtime" \
  2f72d111ddb691cebb90840b5fb1f43f16fc658be9641906a585eff38e4047e4 "$elaborator" |
  sha256sum --check --quiet; then
  echo "Expected the corrected Explorer runtime and elaborator from PR #5526 at 4a95324012cd." >&2
  exit 1
fi

"$LAKE" build --wfail +CompilesToExamples.CompactLayoutScalar.Checks \
  +Silmaril.Compiler.C.Compact.Scalar.Codec
echo "Lake dependency lock used for this run:"
sha256sum lake-manifest.json
sha256sum --check "$fixture/SHA256SUMS"

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
"$LAKE" env lean -DautoImplicit=false -DwarningAsError=true --run "$fixture/Regenerate.lean" \
  "$fixture/field-cast.c" "$out"
"$PYTHON" -I "$fixture/manifest.py" "$out" > "$out/explorer.json"
for artifact in explorer.json field-cast.{ail,core,origins,layout,scalar}.sexp results.tsv; do
  cmp "$fixture/$artifact" "$out/$artifact"
done
cat "$out/results.tsv"
"$PYTHON" -I tools/compiler-explorer/cexplorer.py ingest "$out/explorer.sqlite" "$fixture/explorer.json"

for module in \
  Silmaril.Compiler.C.Compact.LayoutScalar.Defs \
  Silmaril.Proofs.Compiler.C.CompactLayoutScalar.ReadCast \
  Silmaril.Compiler.C.Compact.LayoutScalar.Thms \
  CompilesToExamples.CompactLayoutScalar.Model \
  CompilesToExamples.CompactLayoutScalar.Fixture \
  CompilesToExamples.CompactLayoutScalar.Checks; do
  SILMARIL_REPLAY_MODULE="$module" "$LAKE" env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
