#!/usr/bin/env bash
# Run from the repository root on little-endian x86-64 Linux.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
gcc=${CXX:-g++}
clang=${CLANGXX:-$(lean --print-prefix)/bin/clang}
src=docs/ssa/dwarf/type-layout.cpp
lake build --wfail +Silmaril.Dwarf.Types.Entries.Thms
for cc in "$gcc" "$clang"; do
  "$cc" --version | sed -n '1p'
  for v in 4 5; do
    for mode in natural aligned; do
      dir="$work/$(basename "$cc")-$v-$mode"
      mkdir "$dir"
      flags=(-x c++ -std=c++14 -Wall -Wextra -Werror -O0)
      if [[ $mode == aligned ]]; then flags+=(-DOVERALIGNED); fi
      "$cc" "${flags[@]}" "-gdwarf-$v" -gstrict-dwarf -c "$src" -o "$dir/unit.o"
      "$cc" "${flags[@]}" -isystem "$("$gcc" -print-file-name=include)" -DPROBE -g0 -c "$src" -o "$dir/probe.o"
      "$gcc" "$dir/unit.o" "$dir/probe.o" -o "$dir/probe"
      "$dir/probe" >"$dir/abi"
      objcopy --dump-section .debug_info="$dir/.debug_info" \
        --dump-section .debug_abbrev="$dir/.debug_abbrev" \
        --dump-section .debug_str="$dir/.debug_str" "$dir/probe" "$dir/copy"
      if readelf -WS "$dir/probe" | grep -F .debug_str_offsets >/dev/null; then
        objcopy --dump-section .debug_str_offsets="$dir/.debug_str_offsets" \
          "$dir/probe" "$dir/copy"
      fi
      lake env lean -DautoImplicit=false -DwarningAsError=true \
        --run examples/dwarf/TypeLayout.lean "$dir" "$v" "$mode"
    done
  done
done
