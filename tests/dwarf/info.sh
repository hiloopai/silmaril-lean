#!/usr/bin/env bash
# Check linked executables so section offsets already include relocations.
set -euo pipefail
extra=${1:-}
if [[ -n $extra && $extra != --traversal && $extra != --legality ]]; then
  echo "expected --traversal, --legality or no option" >&2
  exit 1
fi
cd "$(dirname "$0")/../.."
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cat >"$d/first.c" <<'C'
_Static_assert(sizeof(int) == 4, "fixture requires four-byte ints");
int twice(int n) { return n + n; }
C
cat >"$d/second.c" <<'C'
int twice(int);
int main(void) { return twice(3); }
C
cat >"$d/types.c" <<'C'
struct pair { int left; int right; };
struct pair p;
C

# Independently check the scalar widths and arity in IR without debug metadata.
clang -S -emit-llvm -g0 -O0 "$d/first.c" -o "$d/first.ll"
grep -Eq '^define .*i32 @twice\(i32 [^,)]*\)' "$d/first.ll"

extract() {
  local exe=$1 dest=$2 suffix=$3
  mkdir -p "$dest"
  for sec in info abbrev types str str_offsets line_str; do
    if objdump -h "$exe" | grep -F " .debug_$sec$suffix " >/dev/null; then
      objcopy --dump-section ".debug_$sec$suffix=$dest/$sec" "$exe" "$dest/copy"
    fi
  done
}

check() {
  extract "$out/exe" "$out" ""
  if [[ -n $extra ]]; then
    python3 -I tests/dwarf/traversal.py "$out/exe" "$out" info
    if [[ -f $out/types ]]; then
      python3 -I tests/dwarf/traversal.py "$out/exe" "$out" types
    fi
    if [[ $1 == split ]]; then
      python3 -I tests/dwarf/traversal.py "$out/both.dwo" "$out/split" dwo
    fi
  fi
  if [[ $extra == --legality ]]; then
    python3 -I tests/dwarf/legality.py "$out"
  fi
  printf '%s %s ' "${out##*/}" "$1"
  lake env lean -DautoImplicit=false -DwarningAsError=true --run examples/dwarf/Info.lean "$out" "$1"
}

for cc in gcc clang; do
  for v in 4 5; do
    for width in 32 64; do
      out="$d/$cc-v$v-$width"
      mkdir "$out"
      "$cc" -O0 "-gdwarf-$v" "-gdwarf$width" "$d/first.c" "$d/second.c" -o "$out/exe"
      check units
    done
    if [[ $v == 5 ]]; then
      out="$d/$cc-v$v-O2"
      mkdir "$out"
      "$cc" -O2 -gdwarf-5 "$d/first.c" "$d/second.c" -o "$out/exe"
      check units
    fi
    if [[ $cc == gcc ]]; then
      out="$d/$cc-v$v-types"
      mkdir "$out"
      "$cc" -O0 "-gdwarf-$v" -fdebug-types-section "$d/types.c" "$d/first.c" "$d/second.c" -o "$out/exe"
      check types
    fi
  done
  for opt in O0 O2; do
    out="$d/$cc-v5-split-$opt"
    mkdir "$out"
    cat "$d/first.c" "$d/second.c" >"$out/both.c"
    (cd "$out" && "$cc" "-$opt" -gdwarf-5 -gsplit-dwarf -c both.c && "$cc" both.o -o exe)
    extract "$out/both.dwo" "$out/split" ".dwo"
    check split
  done
done
