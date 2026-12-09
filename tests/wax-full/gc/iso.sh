#!/usr/bin/env bash
# Iso-recursive type equality: the reference compiler's verdict on `fn f(v: &A) -> &B { v; }`
# for the pairs that `Lower.GC.Tests` checks against `TypeTable.equiv`/`heapSub`.
# Usage: tests/wax-full/gc/iso.sh path/to/wax-linux-x86_64
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
wax="$1"; tmp="$(mktemp --suffix=.wax)"
while IFS='|' read -r from to; do
  { cat "$here/iso-types.wax"; printf 'fn f(v: &%s) -> &%s { v; }\n' "$from" "$to"; } > "$tmp"
  if "$wax" "$tmp" -f wat >/dev/null 2>&1; then v=accept; else v=reject; fi
  echo "$from -> $to: $v"
done <<'PAIRS'
a1|a2
b1|b2
a1|b3
a1|a3
s|a1
a1|s
a1|a4
w1|w2
c1|p2
p2|f1
PAIRS
rm -f "$tmp"
