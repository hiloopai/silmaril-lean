#!/usr/bin/env bash
# Run with lake env bash tests/dwarf/contributions.sh on little-endian ELF.
set -eu
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo 'int main(void) { return 0; }' > "$tmp/client.c"
for cc in gcc "${CLANG:-clang}"; do
  "$cc" --version | head -1
  for version in 4 5; do
    for width in 4 8; do
      "$cc" "-gdwarf-$version" "-gdwarf$((8 * width))" -c "$tmp/client.c" -o "$tmp/main.o"
      gcc "$tmp/main.o" -o "$tmp/client"
      objcopy --dump-section ".debug_info=$tmp/info" "$tmp/client"
      lean -DwarningAsError=true --run examples/dwarf/Contribution.lean "$tmp/info" "$version" "$width"
    done
  done
done
