#!/usr/bin/env bash
# Run from the repository root. Cross-compilation uses no target headers or linkers.
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
lake build --wfail +Silmaril.Prelude.CUnion.Examples +Silmaril.Prelude.CReflect.Projection
clang="$(lean --print-prefix)/bin/clang"
for t in 64 32 win; do
  lake env lean -DwarningAsError=true --run tests/formats/c-union/Compare.lean "$t" > "$dir/$t.c"
  test "$(grep -c '^_Static_assert' "$dir/$t.c")" -eq 21
done
for t in 64 32; do
  gcc -m"$t" -std=c11 -Werror -fsyntax-only "$dir/$t.c"
  "$clang" -m"$t" -std=c11 -Werror -fsyntax-only "$dir/$t.c"
done
"$clang" --target=x86_64-w64-windows-gnu -std=c11 -Werror -fsyntax-only "$dir/win.c"
echo "21 checks passed on each of five compiler/target combinations"
for compiler in gcc "$clang"; do
  "$compiler" -m64 -std=c11 -Werror "$dir/64.c" -o "$dir/host"
  "$dir/host"
done
