#!/usr/bin/env bash
# Run via lake env bash tests/dwarf/package.sh on little-endian ELF.
set -eu
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for cc in gcc "${CLANG:-clang}"; do
  for x in a b; do
    echo "int $x(void) { return 1; }" > "$tmp/$x.c"
    "$cc" -gdwarf-5 -gsplit-dwarf -c "$tmp/$x.c" -o "$tmp/$x.o"
    objcopy --dump-section ".debug_info.dwo=$tmp/$x.info" \
      --dump-section ".debug_abbrev.dwo=$tmp/$x.abbrev" "$tmp/$x.dwo"
  done
  "${DWP:-llvm-dwp}" "$tmp/a.dwo" "$tmp/b.dwo" -o "$tmp/pkg"
  objcopy --dump-section ".debug_info.dwo=$tmp/pkg.info" \
    --dump-section ".debug_abbrev.dwo=$tmp/pkg.abbrev" \
    --dump-section ".debug_cu_index=$tmp/index" "$tmp/pkg"
  lean -DwarningAsError=true --run examples/dwarf/Package.lean "$tmp" cu
done

# GCC puts the split type unit in the first of two .debug_info.dwo sections.
echo 'struct Flag { int number; }; Flag f;' > "$tmp/t.cc"
g++ -gdwarf-5 -gsplit-dwarf -fdebug-types-section -c "$tmp/t.cc" -o "$tmp/t.o"
objcopy --dump-section ".debug_info.dwo=$tmp/t.info" \
  --dump-section ".debug_abbrev.dwo=$tmp/t.abbrev" "$tmp/t.dwo"
"${DWP:-llvm-dwp}" "$tmp/t.dwo" -o "$tmp/pkg"
objcopy --dump-section ".debug_info.dwo=$tmp/pkg.info" \
  --dump-section ".debug_abbrev.dwo=$tmp/pkg.abbrev" \
  --dump-section ".debug_tu_index=$tmp/index" "$tmp/pkg"
lean -DwarningAsError=true --run examples/dwarf/Package.lean "$tmp" tu
