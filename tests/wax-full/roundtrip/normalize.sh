#!/usr/bin/env bash
# Measure what a Wasm -> Wax -> Wasm round trip through the reference compiler changes.
#
# Usage: normalize.sh WAX WASM_TOOLS FIXTURE.wat [WAX_FLAG...]
#
# Compiles FIXTURE.wat with the reference `wax` (v0.3.0), decompiles the binary to Wax,
# recompiles it, validates both binaries with `wasm-tools validate --features all`, and
# prints two diffs of `wasm-tools print` output:
#   1. full: everything, names and custom sections included;
#   2. payload: after `wasm-tools strip -a` (all custom sections removed: names,
#      target_features, metadata.code.* hints).
# A difference in (2) is a change of the module itself (a normalization the decompiler or
# recompiler applies), not of metadata.
set -euo pipefail
wax=$1 wt=$2 fixture=$3
shift 3
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
"$wax" "$@" "$fixture" -o "$d/a.wasm"
"$wax" "$@" "$d/a.wasm" -o "$d/a.wax"
"$wax" "$@" "$d/a.wax" -o "$d/b.wasm"
"$wt" validate --features all "$d/a.wasm"
"$wt" validate --features all "$d/b.wasm"
for x in a b; do
  "$wt" print "$d/$x.wasm" > "$d/$x.full.wat"
  "$wt" strip -a "$d/$x.wasm" -o "$d/$x.s.wasm"
  "$wt" print "$d/$x.s.wasm" > "$d/$x.payload.wat"
done
echo "== full"
diff "$d/a.full.wat" "$d/b.full.wat" || true
echo "== payload"
diff "$d/a.payload.wat" "$d/b.payload.wat" || true
