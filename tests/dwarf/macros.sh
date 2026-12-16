#!/usr/bin/env bash
# With little-endian ELF, run via lake env bash tests/dwarf/macros.sh.
set -eu
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
printf '#define VALUE 42\n#undef VALUE\nint main(void) { return 0; }\n' > "$tmp/main.c"
for v in 4 5; do
  gcc "-gdwarf-$v" -gstrict-dwarf -g3 -undef -nostdinc -c "$tmp/main.c" -o "$tmp/main.o"
  gcc "$tmp/main.o" -o "$tmp/bin"
  s=macro
  if [ "$v" = 4 ]; then s=macinfo; fi
  objcopy --dump-section ".debug_$s=$tmp/$s" --dump-section ".debug_str=$tmp/str" "$tmp/bin"
  lean -DwarningAsError=true --run examples/dwarf/Macros.lean "$tmp/$s" "$tmp/str" "$v"
done
