#!/usr/bin/env bash
# Linked v5 fixtures. Run from the repository root on little-endian x86-64 Linux.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
clang=${CLANG:-$(lean --print-prefix)/bin/clang}
dwp=${DWP:-llvm-dwp}
lake build --wfail +Silmaril.Dwarf.Package.Thms

dump() {
  local file=$1 dir=$2 suffix=$3 name section
  mkdir "$dir"
  for name in info abbrev line str_offsets str addr loclists rnglists macro cu_index tu_index; do
    section=".debug_${name}${suffix}"
    if [[ $name == *_index ]]; then section=".debug_$name"; fi
    if objdump -h "$file" | grep -F " $section " >/dev/null; then
      objcopy --dump-section "$section=$dir/.debug_$name" "$file" "$tmp/copy"
    fi
  done
}

for mode in gcc clang gcc-tu; do
  work="$tmp/$mode"
  mkdir "$work"
  cc=gcc
  flags=()
  if [[ $mode == clang ]]; then cc=$clang; fi
  if [[ $mode == gcc-tu ]]; then flags=(-fdebug-types-section); fi
  for x in a b; do
    cat >"$work/$x.c" <<SRC
struct R$x { int number; };
struct R$x $x;
_Static_assert(sizeof(struct R$x) == 4 && _Alignof(struct R$x) == 4, "record ABI");
_Static_assert(sizeof(int) == 4 && _Alignof(int) == 4, "scalar ABI");
_Static_assert(__builtin_offsetof(struct R$x, number) == 0, "field offset");
SRC
    "$cc" -Wall -Wextra -Werror -std=c11 -gdwarf-5 -gsplit-dwarf "${flags[@]}" \
      -c "$work/$x.c" -o "$work/$x.o"
    dump "$work/$x.dwo" "$work/$x" .dwo
    if [[ $mode == gcc-tu ]]; then
      # GNU objcopy selects the first of two equally named info sections.
      # Use GNU objdump's ELF extent to isolate the second one as well.
      cp -r "$work/$x" "$work/$x-second"
      read -r size offset < <(objdump -h "$work/$x.dwo" |
        awk '$2 == ".debug_info.dwo" && ++n == 2 { print $3, $6 }')
      dd if="$work/$x.dwo" of="$work/$x-second/.debug_info" bs=1 \
        skip="$((16#$offset))" count="$((16#$size))" status=none
    fi
  done
  echo "int main(void) { return 0; }" >"$work/main.c"
  gcc -g0 "$work/main.c" "$work/a.o" "$work/b.o" -o "$work/main"
  "$dwp" "$work/a.dwo" "$work/b.dwo" -o "$work/main.dwp"
  dump "$work/main" "$work/exe" ""
  dump "$work/main.dwp" "$work/pkg" .dwo
  lake env lean -DautoImplicit=false -DwarningAsError=true \
    --run examples/dwarf/PackageIdentity.lean "$work" "$mode"
done
