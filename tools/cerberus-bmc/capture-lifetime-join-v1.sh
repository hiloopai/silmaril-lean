#!/usr/bin/env bash
# Run both parent captures and the optional identity check in one pinned process.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo "usage: $0 PATCHED_CERBERUS_CHECKOUT NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
checkout=$(realpath "$1")
out=$(realpath -m "$2")
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
pin=b3e11ea334e95359907d4abf9194f0e7fedc6c6a
patch="$root/tools/cerberus-bmc/lifetime-join-v1.patch"
test "$(git -C "$checkout" rev-parse HEAD)" = "$pin"
git -C "$checkout" apply --reverse --check "$patch"
export CERB_INSTALL_PREFIX="$checkout/_build/install/default"
exe="$CERB_INSTALL_PREFIX/bin/cerberus-bmc"
cat_model="$checkout/runtime/bmc/rc11.cat"
source=tests/cerberus/fixtures/lifetime-load-kill.c
mkdir -- "$out"
cd "$root" # Keep the frontend's source path relative, as in the typed fixture.
sha256sum "$exe" "$cat_model" "$source" "$patch" > "$out/inputs.sha256"
cmd=(env SILMARIL_BMC_LIFETIME_TYPED="$out/typed.sexp" CERBERUS_LIFETIME_V1=1 CERBERUS_LIFETIME_JOIN_V1=1
  "$exe" --nolibc --bmc=true --bmc-mode=c --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=8
  --bmc_all_execs=true --bmc_output_model=true --bmc_debug=6 --bmc-cat="$cat_model" "$source")
printf '%q ' "${cmd[@]}" > "$out/command"
printf '\n' >> "$out/command"
status=0
timeout 60s "${cmd[@]}" > "$out/stdout" 2> "$out/stderr" || status=$?
printf '%s\n' "$status" > "$out/exit-status"
[[ $status == 0 ]]
{ printf 'cerberus-pin %s\n' "$pin"; grep '^LIFETIME ' "$out/stderr"; } > "$out/lifetime.trace"
{ printf 'cerberus-pin %s\n' "$pin"; grep '^LIFETIME_JOIN ' "$out/stderr"; } > "$out/join.trace"
