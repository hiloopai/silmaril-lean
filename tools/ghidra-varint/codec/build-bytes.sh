#!/usr/bin/env bash
# Rebuild the three linked functions with Debian GCC 14.2.0-19 and binutils 2.44-3.
set -euo pipefail
if (( $# > 1 )); then
  echo "usage: $0 [path/to/sqlite3.c]" >&2
  exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if (( $# == 1 )); then
  digest=e3f5d6901e7492af4a1fc8c4d745cae84c264942524c3fbfc02b82a5ca8818c8
  if [[ $(sha256sum < "$1") != "$digest  -" ]]; then
    echo "expected the SQLite 3.50.4 amalgamation" >&2
    exit 1
  fi
  sed -n '36688,36900p' < "$1" > "$tmp/excerpt"
  tail -n +13 "$(dirname "$0")/codec.c" | diff -u "$tmp/excerpt" -
fi
cd "$(dirname "$0")"

"${CC:-gcc}" -m64 -march=x86-64 -mtune=generic -fcf-protection=none \
  -O2 -DNDEBUG -fkeep-static-functions -ffunction-sections \
  -c codec.c -o "$tmp/codec.o"
# Resolve the jump from sqlite3PutVarint to putVarint64 before extracting .text.
"${LD:-ld}" -Ttext=0 -e 0 "$tmp/codec.o" -o "$tmp/codec"
"${NM:-nm}" -n -S -t d --defined-only "$tmp/codec" | \
  awk '$3 == "t" {print $4, $1+0, $2+0}' > "$tmp/symbols"
diff -u - "$tmp/symbols" <<'EOF'
putVarint64 0 191
sqlite3PutVarint 192 65
sqlite3GetVarint 272 512
EOF
"${OBJCOPY:-objcopy}" -O binary -j .text "$tmp/codec" "$tmp/codec.bin"
od -An -v -tx1 -w32 "$tmp/codec.bin" | tr -d ' ' > "$tmp/codec.hex"
diff -u codec.hex "$tmp/codec.hex"
