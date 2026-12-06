#!/bin/sh
# Check the handlers-lane fixtures against the reference Wax compiler.
#
# Usage: check.sh path/to/wax-linux-x86_64
#
# The binary is the v0.3.0 release asset of https://github.com/ocsigen/wax
# (commit a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047); its SHA-256 is checked.
# Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.Tests compares with these files.
#
# 1. handlers.wax, divergence.wax, e2e.wax, checked.wax and operands.wax compile (`--validate -f wat --unfold`) to exactly
#    the .wat files of the same names.
# 2. Decompiler-facing: decompile/kinds.wat, which uses every catch and resume-handler
#    kind, decompiles to exactly decompile/kinds.wax. That compiles back to the original
#    WAT, up to upstream's rename of the keyword `catch` to `catch_2`
#    (decompile/kinds.roundtrip.wat).
# 3. pipeline.wax, legacy.wax, ascribe.wax, ascribe-upcast.wax, holes.wax,
#    holes-legacy.wax, infer.wax, params.wax and params-legacy.wax compile
#    (`--validate -f wasm`) to exactly the bytes in the .wasm.hex files of the same
#    names, and ascribe-downcast.wax and infer-reject.wax are rejected. Those bytes are what
#    Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.PipelineTests compares with.
# 4. Upstream language restrictions: each line of rejects.txt, appended to the type and
#    tag declarations of handlers.wax (its first 12 lines), is rejected.
# 5. Compiler boundaries: each line of boundaries.txt, appended the same way, is
#    accepted. The Lean tests report each one as not implemented.
set -eu
wax=$1
dir=$(dirname "$0")
want=b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed
got=$(sha256sum "$wax" | cut -d' ' -f1)
[ "$got" = "$want" ] || { echo "unexpected wax binary: $got" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in handlers divergence e2e checked operands; do
  "$wax" "$dir/$f.wax" --validate -f wat --unfold 2>/dev/null > "$tmp/$f.wat"
  diff -u "$dir/$f.wat" "$tmp/$f.wat"
done
"$wax" "$dir/decompile/kinds.wat" --validate -f wax 2>/dev/null > "$tmp/kinds.wax"
diff -u "$dir/decompile/kinds.wax" "$tmp/kinds.wax"
"$wax" "$dir/decompile/kinds.wax" --validate -f wat --unfold 2>/dev/null > "$tmp/rt.wat"
diff -u "$dir/decompile/kinds.roundtrip.wat" "$tmp/rt.wat"
"$wax" "$dir/decompile/kinds.wat" -f wat --unfold 2>/dev/null \
  | sed 's/^(func \$catch (param/(func $catch_2 (param/' > "$tmp/orig.wat"
diff -u "$tmp/orig.wat" "$tmp/rt.wat"
for f in pipeline legacy ascribe ascribe-upcast holes holes-legacy infer params params-legacy legacy-dead; do
  "$wax" "$dir/$f.wax" --validate -f wasm -o "$tmp/$f.wasm" 2>/dev/null
  od -An -tx1 -v "$tmp/$f.wasm" | tr -d ' \n' > "$tmp/$f.hex"
  echo >> "$tmp/$f.hex"
  diff -u "$dir/$f.wasm.hex" "$tmp/$f.hex"
done
for f in ascribe-downcast infer-reject; do
  if "$wax" "$dir/$f.wax" --validate -f wasm -o "$tmp/d.wasm" 2>/dev/null; then
    echo "$f.wax was accepted" >&2; exit 1
  fi
done
check() {
  n=0
  while IFS= read -r body; do
    n=$((n + 1))
    { head -n 12 "$dir/handlers.wax"; echo "$body"; } > "$tmp/r.wax"
    if "$wax" "$tmp/r.wax" --validate -f wat > /dev/null 2>&1; then r=accepted; else r=rejected; fi
    [ "$r" = "$2" ] || { echo "$1 $n was $r: $body" >&2; exit 1; }
  done < "$dir/$1.txt"
  echo "$n"
}
r=$(check rejects rejected)
pr=$(check params-rejects rejected)
b=$(check boundaries accepted)
echo "goldens and decompiler round trip match; $r restrictions rejected; $pr parameter rejections; $b boundaries accepted"
