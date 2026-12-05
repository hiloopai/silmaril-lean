#!/usr/bin/env bash
# Reproduce the reference evidence of the calls lane (Lower.CallsTests).
# Usage: tests/wax-full/calls/reference.sh path/to/wax-linux-x86_64 [path/to/wasm-tools]
#   1. checks the release binary (ocsigen/wax v0.3.0) against its SHA-256;
#   2. compiles calls.wax, hints.wax, indices.wax, decompile.wax and compose.wax
#      (calls nested in operators and lets: the composition check) to WAT and
#      compares each with its .expected.wat;
#   3. with wasm-tools (1.264.0), checks the binary type indices of indices.wax
#      (indices.expected.binary.txt, names stripped);
#   4. decompiles decompile.wax's binary and compares with decompile.roundtrip.wax:
#      the reference decompiler fuses `table.get; call_ref` into `t[i](7)`;
#   5. checks that each rejected body below is rejected with its diagnostic.
set -euo pipefail
wax=$1
here=$(cd "$(dirname "$0")" && pwd)
echo "b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed  $wax" | sha256sum -c --quiet
"$wax" -X custom-descriptors "$here/calls.wax" -f wat | diff -u "$here/calls.expected.wat" -
echo "calls.wax: matches calls.expected.wat"
for f in hints indices decompile compose; do
  "$wax" "$here/$f.wax" -f wat | diff -u "$here/$f.expected.wat" -
  echo "$f.wax: matches $f.expected.wat"
done
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
if [ $# -ge 2 ]; then
  "$wax" "$here/indices.wax" -o "$tmp/i.wasm"
  "$2" strip -a "$tmp/i.wasm" -o "$tmp/is.wasm"
  "$2" print "$tmp/is.wasm" | grep -E 'call_indirect|call_ref' | sed 's/^ *//' |
    diff -u "$here/indices.expected.binary.txt" -
  echo "indices.wax: binary type indices match"
fi
"$wax" "$here/decompile.wax" -o "$tmp/d.wasm"
"$wax" "$tmp/d.wasm" -f wax | diff -u "$here/decompile.roundtrip.wax" -
echo "decompile.wax: reference decompilation matches decompile.roundtrip.wax"
status=0
while IFS='|' read -r body msg; do
  [ -z "$body" ] && continue
  printf 'type ft = fn(x: i32) -> i32;\ntable u: &?func [4];\ntable s: &?extern [4];\nfn id(x: i32) -> i32 { x; }\nfn id2(x: i32) -> i32 { x; }\nfn w() -> i64 { 1; }\nfn t(g: &ft) -> i32 { %s }\n' "$body" > "$tmp/r.wax"
  if out=$("$wax" "$tmp/r.wax" -f wat 2>&1); then
    echo "ACCEPTED (expected a rejection): $body"; status=1
  elif ! tr '\n' ' ' <<<"$out" | tr -s ' ' | grep -qF "$msg"; then
    echo "REJECTED with another diagnostic: $body"; echo "$out" | head -3; status=1
  else
    echo "rejected: $body"
  fi
done <<'CASES'
id(x: 1);|Labelled arguments are only allowed
g(x: 1);|Labelled arguments are only allowed
#[targets(id: 0.5)] id(1);|A call-target hint may only prefix an indirect call
#[targets(id: 0.5)] become id(1);|A call-target hint may only prefix an indirect call
#[targets(g: 0.5)] g(1);|The function 'g' is not bound
#[targets(id: 0.6, id2: 0.6)] g(1);|add up to 120%
id(1, 2);|expects 1 operand(s) but 2
id();|expects 1 operand(s) but 0
id(1.5);|is expected to have type 'i32'
become w();|This expression has type 'i64' but is expected to have type 'i32'
let x = 1; x(2);|Expected function.
u[0](7);|Expected function.
(s[0] as &ft)(1);|cannot be cast to the target type
i64::add128;|can only be used as a function call
i64::foo(1);|There is no 'i64::foo' intrinsic
foo::bar(1);|There is no 'foo::bar' intrinsic
i64::add128(1, 2);|expects 4 operand(s) but 2
atomic::fence(1); 0;|expects 0 operand(s) but 1
let (p, q) = #[targets(id: 0.5)] i64::add128(1, 2, 3, 4); 0;|A call-target hint may only prefix an indirect call (call_ref or
#[freq = 4] atomic::fence(); 0;|An instruction-frequency hint may only prefix a call or a control
CASES
# A nullable reference where a non-null one is expected.
printf 'type ft = fn(x: i32) -> i32;\nfn apply(g: &ft, x: i32) -> i32 { 0; }\nfn p(h: &?ft) -> i32 { apply(h, 2); }\n' > "$tmp/n.wax"
if out=$("$wax" "$tmp/n.wax" -f wat 2>&1); then
  echo "ACCEPTED (expected a rejection): &?ft argument for &ft"; status=1
elif grep -qF "expected to have type '&ft'" <<<"$out"; then
  echo "rejected: apply(h, 2) with h: &?ft"
else
  echo "REJECTED with another diagnostic: &?ft argument"; status=1
fi
# A frequency hint on `become atomic::fence()` lands on its `return`.
printf 'fn f() { #[freq = 4] become atomic::fence(); }\n' > "$tmp/f.wax"
if "$wax" "$tmp/f.wax" -f wat >/dev/null 2>&1; then
  echo "ACCEPTED (expected a rejection): #[freq] become atomic::fence()"; status=1
else
  echo "rejected: #[freq = 4] become atomic::fence();"
fi
# `become` on an intrinsic needs a function returning (i64, i64).
printf 'fn w(a: i64, b: i64) -> (i64, i64) { #[freq = 4] become i64::add128(a, b, a, b); }\n' > "$tmp/w.wax"
if out=$("$wax" "$tmp/w.wax" -f wat 2>&1); then
  echo "ACCEPTED (expected a rejection): #[freq] become i64::add128"; status=1
elif tr '\n' ' ' <<<"$out" | tr -s ' ' | grep -qF "An instruction-frequency hint may only prefix a call or a control"; then
  echo "rejected: #[freq = 4] become i64::add128(a, b, a, b);"
else
  echo "REJECTED with another diagnostic: #[freq] become i64::add128"; status=1
fi
exit $status
