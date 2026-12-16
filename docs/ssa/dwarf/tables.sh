#!/usr/bin/env bash
# Linked x86-64 ELF, one externally visible function per compilation unit.
set -euo pipefail
cd "$(dirname "$0")/../../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo 'int helper(int x) { return x + 7; }' > "$tmp/a.c"
echo 'int helper(int); int main(void) { return helper(3); }' > "$tmp/b.c"
for opt in -O0 -O2; do
  for width in 32 64; do
    "${CLANG:-clang}" "$opt" -gdwarf-5 -gdwarf32 -c "$tmp/a.c" -o "$tmp/a.o"
    "${CLANG:-clang}" "$opt" -gdwarf-5 "-gdwarf$width" -c "$tmp/b.c" -o "$tmp/b.o"
    gcc "$tmp/a.o" "$tmp/b.o" -o "$tmp/linked"
    for s in .debug_addr .debug_abbrev .debug_info; do
      objcopy --dump-section "$s=$tmp/$s" "$tmp/linked"
    done
    nm --radix=d "$tmp/linked" > "$tmp/symbols"
    a=$(awk '$3 == "helper" {print $1 + 0}' "$tmp/symbols")
    b=$(awk '$3 == "main" {print $1 + 0}' "$tmp/symbols")
    lean -DwarningAsError=true --run examples/dwarf/AddressTables.lean "$tmp" "$a" "$b"
  done
done
