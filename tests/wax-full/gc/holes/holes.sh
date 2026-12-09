#!/usr/bin/env bash
# Struct literals with stack holes, against wax v0.3.0 (`Elab.GC.structHoles`).
# Usage: tests/wax-full/gc/holes/holes.sh path/to/wax-linux-x86_64 path/to/wax-full-lean
# - holes.wax, holes_desc.wax: both compilers accept; their binaries must be byte-identical.
# - rejects.txt: both must reject, each with a diagnostic of the listed category.
# - known.txt: the reference accepts; wax-full-lean rejects with the listed category (the
#   documented gap).
# Exits non-zero on any other outcome.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; W="$1"; L="$2"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bad=0

for f in holes holes_desc; do
  x=(); lx=(); [ "$f" = holes_desc ] && { x=(-X custom-descriptors); lx=(-X custom-descriptors=on); }
  "$W" "${x[@]}" "$here/$f.wax" -f wasm -o "$tmp/r.wasm"
  "$L" "$here/$f.wax" -f wasm -o "$tmp/c.wasm" "${lx[@]}"
  if cmp -s "$tmp/r.wasm" "$tmp/c.wasm"; then echo "accept $f: identical bytes"
  else echo "accept $f: BYTES DIFFER"; bad=1; fi
done

# The diagnostic of a category, in each compiler's wording.
matches() { # category file reference|lean
  case "$1:$3" in
    before_hole:reference) grep -q "occurs before a hole" "$2" ;;
    before_hole:lean) grep -q "occurs before a hole" "$2" ;;
    type_mismatch:reference) grep -qE "has type '.*' but is expected to have type" "$2" ;;
    type_mismatch:lean) grep -q "type mismatch" "$2" ;;
    *) return 1 ;;
  esac
}

run() { # file wanted-reference-verdict
  while IFS='|' read -r name cat flags src; do
    case "$name" in ''|\#*) continue;; esac
    printf '%b\n' "$src" > "$tmp/$name.wax"
    x=(); lx=(); [ "$flags" = custom-descriptors ] && { x=(-X custom-descriptors); lx=(-X custom-descriptors=on); }
    if "$W" "${x[@]}" "$tmp/$name.wax" -f wat >/dev/null 2>"$tmp/r.err"; then r=accept; else r=reject; fi
    if "$L" "$tmp/$name.wax" -f wat "${lx[@]}" >/dev/null 2>"$tmp/c.err"; then c=accept; else c=reject; fi
    echo "$name: reference $r ($(head -1 "$tmp/r.err" | sed 's/^Error: *//')), lean $c ($(head -1 "$tmp/c.err"))"
    ok=1
    [ "$r" = "$2" ] && [ "$c" = reject ] || ok=0
    matches "$cat" "$tmp/c.err" lean || ok=0
    if [ "$2" = reject ]; then matches "$cat" "$tmp/r.err" reference || ok=0; fi
    [ $ok = 1 ] || { echo "  UNEXPECTED (wanted $cat)"; bad=1; }
  done < "$1"
}
run "$here/rejects.txt" reject
run "$here/known.txt" accept
exit $bad
