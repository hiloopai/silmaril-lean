#!/usr/bin/env bash
# Check the four asserted binding roots at the standalone lifetime checkpoint.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo "usage: $0 PATCHED_CERBERUS_CHECKOUT NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
checkout=$(realpath "$1")
out=$(realpath -m "$2")
dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
fixtures="$dir/../../tests/cerberus/fixtures"
prefix="$fixtures/lifetime-load-kill"
git -C "$checkout" apply --reverse --check "$dir/lifetime-origin-v1.patch"
git -C "$checkout" apply --reverse --check "$dir/lifetime-producers-v1.patch"
mkdir -- "$out"
SILMARIL_BMC_LIFETIME_ORIGIN_TYPED="$out/origin.sexp" \
  "$dir/capture-lifetime-join-v1.sh" "$checkout" "$out/capture"
cmp "$out/origin.sexp" "$prefix-origin-v1.sexp"
cmp "$out/origin.sexp.creates" "$prefix-origin-v1.creates"
cmp "$out/capture/typed.sexp" "$prefix-typed-v1.sexp"
cmp "$out/capture/join.trace" "$prefix-join-v1.trace"
cmp "$out/capture/lifetime.trace" "$prefix-v1.trace"
grep '^LIFETIME_PRODUCERS ' "$out/capture/stderr" > "$out/producers.trace"
printf '%s\n' 'LIFETIME_PRODUCERS slots local=20 global-create=33 install=34 weak=6; load=5/1 kill=4/2; wrong-alias=same-value-rejected' |
  cmp - "$out/producers.trace"
