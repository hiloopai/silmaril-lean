#!/usr/bin/env bash
# divergence.txt against wax v0.3.0 and wax-full-lean (see the file's header).
# Usage: tests/wax-full/gc/holes/divergence.sh path/to/wax-linux-x86_64 path/to/wax-full-lean
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; W="$1"; L="$2"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
decls='type S = {x: i32, y: f64};\ntype P = {a: i32, b: i32};\n'
ref_re() { case "$1" in
  type_mismatch) echo "but is expected to have type" ;; underflow) echo "value(s) from the stack" ;;
  remains) echo "remains on the stack" ;; before_hole) echo "occurs before a hole" ;; *) echo "^$" ;; esac; }
bad=0
while IFS='|' read -r name ref lean cat src; do
  case "$name" in ''|\#*) continue;; esac
  f="$tmp/$name.wax"; printf '%b%s\n' "$decls" "$src" > "$f"
  if "$W" "$f" -f wasm -o "$tmp/r.wasm" 2>"$tmp/r.err"; then r=accept; else r=reject; fi
  if "$L" "$f" -f wasm -o "$tmp/c.wasm" 2>"$tmp/c.err"; then c=accept; else c=reject; fi
  if [ "$c" = accept ]; then s=ok
  elif grep -q "invalid output" "$tmp/c.err"; then s=late
  elif [ "$r" = accept ]; then s=gap
  else s=ok; fi
  [ "$r$c" = rejectaccept ] && s=WRONG-ACCEPT
  [ "$r" = accept ] && [ "$c" = reject ] && s=gap
  ok=1; [ "$r" = "$ref" ] && [ "$s" = "$lean" ] || ok=0
  [ "$r" = reject ] && { grep -q "$(ref_re "$cat")" "$tmp/r.err" || ok=0; }
  if [ "$r$c" = acceptaccept ]; then cmp -s "$tmp/r.wasm" "$tmp/c.wasm" || { s="$s, BYTES DIFFER"; ok=0; }; fi
  echo "$name: reference $r, lean $c ($s)"
  [ $ok = 1 ] || { echo "  UNEXPECTED (listed $ref/$lean)"; bad=1; }
done < "$here/divergence.txt"
exit $bad
