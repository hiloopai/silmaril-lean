#!/usr/bin/env bash
# Rebuild the pinned x86-64 function with Debian GCC 14.2.0-19 and binutils 2.44-3.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"${CC:-gcc}" -m64 -march=x86-64 -mtune=generic -fcf-protection=none \
  -O2 -DNDEBUG -fkeep-static-functions -ffunction-sections \
  -c length.c -o "$tmp/length.o"
"${OBJCOPY:-objcopy}" -O binary -j .text.sqlite3VarintLen \
  "$tmp/length.o" "$tmp/length.bin"
od -An -v -tx1 "$tmp/length.bin" | tr -d '[:space:]' > "$tmp/length.hex"
printf '\n' >> "$tmp/length.hex"
diff -u length.hex "$tmp/length.hex"
