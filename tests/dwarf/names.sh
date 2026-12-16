#!/usr/bin/env bash
# With little-endian ELF and GNU binutils, run via lake env bash tests/dwarf/names.sh.
set -eu
export LC_ALL=C
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo 'int main(void) { return 0; }' > "$tmp/main.c"
for cc in gcc "${CLANG:-clang}"; do
  for v in 4 5; do
    "$cc" "-gdwarf-$v" -gpubnames -c "$tmp/main.c" -o "$tmp/main.o"
    gcc "$tmp/main.o" -o "$tmp/bin"
    if [ "$cc" = gcc ]; then
      kind=aranges
      sections="pubnames pubtypes aranges"
    elif [ "$v" = 4 ]; then
      kind=public
      sections="pubnames pubtypes"
    else
      kind=names
      sections="names str"
    fi
    for s in $sections; do objcopy --dump-section ".debug_$s=$tmp/$s" "$tmp/bin"; done
    readelf --debug-dump=info "$tmp/bin" > "$tmp/info"
    sub=$(sed -n 's/.*<1><\([0-9a-f]*\)>:.*(DW_TAG_subprogram).*/\1/p' "$tmp/info")
    base=$(sed -n 's/.*<1><\([0-9a-f]*\)>:.*(DW_TAG_base_type).*/\1/p' "$tmp/info")
    read -r pc size _ < <(nm -S "$tmp/bin" | grep ' T main$')
    lean -DwarningAsError=true --run examples/dwarf/Names.lean "$tmp" "$kind" \
      "$((16#$sub))" "$((16#$base))" "$((16#$pc))" "$((16#$size))"
  done
done
