#!/usr/bin/env bash
# Check the gc lane's golden WAT (gc, iso, seg, desc, boc, join) and type-equality verdicts from the reference compiler and print the
# unfolded lines that `Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Tests` compares against.
#
# Usage: tests/wax-full/gc/golden.sh path/to/wax-linux-x86_64 path/to/SHA256SUMS
# The binary is the `v0.3.0` release asset of https://github.com/ocsigen/wax (commit
# a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047); its digest is checked against the release's
# SHA256SUMS. The script fails if gc.wat changes.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
wax="$1"; sums="$2"
expected="$(awk '$2 ~ /wax-linux-x86_64$/ {print $1}' "$sums")"
actual="$(sha256sum "$wax" | cut -d' ' -f1)"
[ "$expected" = "$actual" ] || { echo "error: $wax does not match SHA256SUMS" >&2; exit 1; }
tmp="$(mktemp)"
for f in gc iso seg desc boc join brnull brdesc; do
  flags=(); case "$f" in desc|brdesc) flags=(-X custom-descriptors);; esac
  "$wax" "${flags[@]}" "$here/$f.wax" -f wat -o "$tmp"
  diff -u "$here/$f.wat" "$tmp"
  python3 -I "$here/unfold.py" "$tmp"
done
# Strings: compared after desugaring (`array.new_fixed`), through the binary.
"$wax" "$here/str.wax" -f wasm -o "$tmp.wasm"
"$wax" "$tmp.wasm" -f wat | diff -u "$here/str.wat" -
rm -f "$tmp.wasm"
"$here/iso.sh" "$wax" | diff -u "$here/iso.expected" -
"$here/typedefs.sh" "$wax" | diff -u "$here/typedefs.expected" -
rm -f "$tmp"
