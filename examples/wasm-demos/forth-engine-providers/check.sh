#!/bin/sh
# From the repository root, with WABT, Node and the pinned Lake on PATH.
set -eu
dir=examples/wasm-demos/forth-engine-providers
out=$(mktemp)
trap 'rm -f "$out"' EXIT
for mode in signed unsigned; do
  wat2wasm "$dir/$mode.wat" -o "$out"
  cmp "$out" "$dir/$mode.wasm"
  wasm-validate "$out"
done
wat2wasm "$dir/client.wat" -o "$out"
node "$dir/test.mjs" "$out"

# Re-elaborate the file identity checks even when Lake has cached their build.
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Providers.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Wasm/Execution/ForthEngine/Providers/Tests.lean
