#!/usr/bin/env bash
# Compile only repository-owned sources. Never execute a linked fixture.
set -euo pipefail
cd "$(dirname "$0")/../../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for cc in gcc clang; do
  for v in 4 5 dwo; do
    if [[ $cc = clang && $v = dwo ]]; then continue; fi
    root=$tmp/$cc-$v
    mkdir "$root"
    cp tests/dwarf/Macros/{main.c,more.h} "$root/"
    (
      cd "$root"
      flags=(-std=c17 -undef -nostdinc "-gdwarf-${v/dwo/5}" -g3)
      if [[ $cc = gcc ]]; then flags+=(-gstrict-dwarf); else flags+=(-fdebug-macro); fi
      "$cc" "${flags[@]}" -E -dD -x c /dev/null > options
      suffix=
      if [[ $v = dwo ]]; then
        "$cc" "${flags[@]}" -gsplit-dwarf -c main.c
        bin=main.dwo
        suffix=.dwo
      else
        "$cc" "${flags[@]}" -c main.c
        "$cc" main.o -o fixture
        bin=fixture
      fi
      objdump -h "$bin" | awk '{print $2}' > names
      dump=()
      for s in info abbrev line str str_offsets line_str macro macinfo; do
        name=.debug_$s$suffix
        if grep -Fxq "$name" names; then dump+=(--dump-section "$name=$s"); fi
      done
      objcopy "${dump[@]}" "$bin" copy
    )
    lean -DwarningAsError=true --run examples/dwarf/Macros/History.lean "$root" "$cc" "$v"
  done
done
