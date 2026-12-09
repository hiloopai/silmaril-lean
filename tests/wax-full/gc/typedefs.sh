#!/usr/bin/env bash
# The reference compiler's verdict on each type section of typedefs.txt (one per line,
# `\n` for a newline), compiled with -X custom-descriptors: `ok`, or its first error
# message. `Lower.GC.Tests` checks `TypeTable.checkDefs` against typedefs.expected.
# Usage: tests/wax-full/gc/typedefs.sh path/to/wax-linux-x86_64
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
wax="$1"; tmp="$(mktemp --suffix=.wax)"; err="$(mktemp)"
while IFS= read -r line; do
  printf '%b\n' "$line" > "$tmp"
  if "$wax" -X custom-descriptors "$tmp" -f wat >/dev/null 2>"$err"; then echo ok
  else sed -n 's/^Error: *//p' "$err" | head -1; fi
done < "$here/typedefs.txt"
rm -f "$tmp" "$err"
