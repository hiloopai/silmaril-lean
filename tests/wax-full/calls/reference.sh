#!/usr/bin/env bash
# Reproduce the reference evidence of the calls lane (Lower.CallsTests).
# Usage: tests/wax-full/calls/reference.sh path/to/wax-linux-x86_64
#   1. checks the release binary (ocsigen/wax v0.3.0) against its SHA-256;
#   2. compiles calls.wax to WAT and compares it with calls.expected.wat;
#   3. checks that each rejected body below is rejected with its diagnostic.
set -euo pipefail
wax=$1
here=$(cd "$(dirname "$0")" && pwd)
echo "b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed  $wax" | sha256sum -c --quiet
"$wax" -X custom-descriptors "$here/calls.wax" -f wat | diff -u "$here/calls.expected.wat" -
echo "calls.wax: matches calls.expected.wat"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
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
CASES
exit $status
