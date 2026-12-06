#!/bin/sh
# Check the function-end retag arity fixtures against the reference Wax compiler.
#
# Usage: check.sh path/to/wax-linux-x86_64 path/to/wasm-tools
#
# The wax binary is the v0.3.0 release asset of https://github.com/ocsigen/wax (commit
# a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047); its SHA-256 is checked.
# 1. accept.wax, accept-legacy.wax and roundtrip.wax compile (`--validate -f wasm`) to
#    exactly the bytes in the matching .wasm.hex files, which wasm-tools validates.
#    Silmaril.Wasm.Wax.Full.Compile.Lower.RetagArityTests compares the production pipeline
#    with these bytes.
# 2. roundtrip.input.wasm.hex is roundtrip.wat assembled by wasm-tools. roundtrip.wax is the
#    output of `wax-decompile` on it (RetagArityTests runs the decompiler on these bytes and
#    checks this text); its bytes, custom sections stripped, print as roundtrip.wat's do.
# 3. Each line of rejects.txt, after `tag c();`, is rejected.
set -eu
wax=$1
wt=$2
dir=$(dirname "$0")
want=b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed
got=$(sha256sum "$wax" | cut -d' ' -f1)
[ "$got" = "$want" ] || { echo "unexpected wax binary: $got" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in accept accept-legacy roundtrip; do
  "$wax" "$dir/$f.wax" --validate -f wasm -o "$tmp/$f.wasm" 2>/dev/null
  "$wt" validate --features all "$tmp/$f.wasm"
  od -An -tx1 -v "$tmp/$f.wasm" | tr -d ' \n' > "$tmp/$f.hex"
  echo >> "$tmp/$f.hex"
  diff -u "$dir/$f.wasm.hex" "$tmp/$f.hex"
done
"$wt" parse "$dir/roundtrip.wat" -o "$tmp/in.wasm"
od -An -tx1 -v "$tmp/in.wasm" | tr -d ' \n' > "$tmp/in.hex"
echo >> "$tmp/in.hex"
diff -u "$dir/roundtrip.input.wasm.hex" "$tmp/in.hex"
"$wt" strip --all "$tmp/roundtrip.wasm" | "$wt" print > "$tmp/a.wat"
"$wt" parse "$dir/roundtrip.wat" | "$wt" strip --all | "$wt" print > "$tmp/b.wat"
diff -u "$tmp/b.wat" "$tmp/a.wat"
n=0
while IFS= read -r body; do
  n=$((n + 1))
  printf 'tag c();\n%s\n' "$body" > "$tmp/r.wax"
  if "$wax" "$tmp/r.wax" --validate -f wasm -o "$tmp/r.wasm" > /dev/null 2>&1; then
    echo "reject $n was accepted: $body" >&2; exit 1
  fi
done < "$dir/rejects.txt"
echo "accept, accept-legacy and roundtrip match and validate; roundtrip is roundtrip.wat; $n bodies rejected"
