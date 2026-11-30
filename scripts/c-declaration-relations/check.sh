#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

clang=${CLANG:-clang-19}
clang_hash=0a3c55936ac43954fbe4914e6e73b577ca9e35e75d89ef13d3e28c187f41ca1a
printf '%s  %s\n' "$clang_hash" "$(command -v "$clang")" | sha256sum --check

flags=(-std=c17 -pedantic-errors -Werror -nostdinc -fno-short-enums -fsyntax-only)
"$clang" "${flags[@]}" --target=x86_64-unknown-linux-gnu -DEXPECT_LONG=8 packet.c
"$clang" "${flags[@]}" --target=i386-unknown-linux-gnu -DEXPECT_LONG=4 packet.c
printf '%s\n' 'Clang layout assertions passed for x86-64 and i386.'
