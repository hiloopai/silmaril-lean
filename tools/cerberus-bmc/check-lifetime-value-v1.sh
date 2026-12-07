#!/usr/bin/env bash
# Replay the standalone native value join, then check the wire against a Raw run.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo "usage: $0 PATCHED_CERBERUS_CHECKOUT NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
checkout=$(realpath "$1")
out=$(realpath -m "$2")
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
pin=b3e11ea334e95359907d4abf9194f0e7fedc6c6a
patch="$root/tools/cerberus-bmc/lifetime-value-v1.patch"
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$pin" ]]
git -C "$checkout" apply --reverse --check "$patch"
mkdir -- "$out"
cd "$root"
export CERB_INSTALL_PREFIX="$checkout/_build/install/default"
exe="$CERB_INSTALL_PREFIX/bin/cerberus-bmc"
model="$checkout/runtime/bmc/rc11.cat"
fixture=tests/cerberus/fixtures/lifetime-load-kill
sha256sum "$exe" "$model" "$fixture.c" "$patch" > "$out/inputs.sha256"
cmd=(env SILMARIL_BMC_LIFETIME_VALUE_V1=1 SILMARIL_BMC_LIFETIME_ORIGIN_TYPED="$out/origin.sexp"
  SILMARIL_BMC_LIFETIME_TYPED="$out/typed.sexp" CERBERUS_LIFETIME_V1=1 CERBERUS_LIFETIME_JOIN_V1=1
  "$exe" --nolibc --bmc=true --bmc-mode=c --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=8
  --bmc_all_execs=true --bmc_output_model=false --bmc_debug=6 --bmc-cat="$model" "$fixture.c")
printf '%q ' "${cmd[@]}" > "$out/command"
printf '\n' >> "$out/command"
timeout 60s "${cmd[@]}" > "$out/stdout" 2> "$out/stderr"
{ printf 'cerberus-pin %s\n' "$pin"; grep '^LIFETIME ' "$out/stderr"; } > "$out/lifetime.trace"
{ printf 'cerberus-pin %s\n' "$pin"; grep '^LIFETIME_JOIN ' "$out/stderr"; } > "$out/join.trace"
grep '^LIFETIME_VALUE ' "$out/stderr" > "$out/value.trace"
for pair in 'typed.sexp typed-v1.sexp' 'origin.sexp origin-v1.sexp' 'origin.sexp.creates origin-v1.creates' \
  'lifetime.trace v1.trace' 'join.trace join-v1.trace'; do
  read -r actual expected <<< "$pair"
  cmp "$out/$actual" "$fixture-$expected"
done
lake env lean tests/cerberus/BmcLifetimeOrigins.lean > "$out/raw.stdout"
lake env lean --run tests/cerberus/BmcLifetimeValue.lean \
  "$out/value.trace" "$out/join.trace" "$out/raw.stdout" | tee "$out/check.stdout"
