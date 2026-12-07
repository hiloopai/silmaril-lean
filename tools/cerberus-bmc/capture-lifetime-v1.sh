#!/usr/bin/env bash
# Opt-in recorder for the reviewed one-pair observer. Not a general VC exporter.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo 'usage: capture-lifetime-v1.sh PATCHED_PINNED_CHECKOUT NEW_OUTPUT_DIRECTORY' >&2
  exit 2
fi
checkout=$(realpath "$1")
root=$(cd "$(dirname "$0")/../.." && pwd)
pin=b3e11ea334e95359907d4abf9194f0e7fedc6c6a
patch="$root/tools/cerberus-bmc/lifetime-vc-v1.patch"
source="$root/tests/cerberus/fixtures/lifetime-load-kill.c"
[[ $(git -C "$checkout" rev-parse HEAD) == "$pin" ]]
git -C "$checkout" -c core.abbrev=7 diff --no-ext-diff --no-color --binary HEAD |
  awk '$0 == " " { $0 = "" } { print }' | cmp - "$patch"
mkdir "$2"
out=$(realpath "$2")
make -C "$checkout" PROFILE=release cerberus-bmc >"$out/build.log" 2>&1
export CERB_INSTALL_PREFIX="$checkout/_build/install/default"
exe="$CERB_INSTALL_PREFIX/bin/cerberus-bmc"
cat_model="$checkout/runtime/bmc/rc11.cat"
cd "$out"
"$exe" --version >version 2>version.stderr
grep -Fx 'git-b3e11ea-dirty' version
sha256sum "$exe" "$cat_model" "$source" "$patch" >inputs.sha256
cmd=(env CERBERUS_LIFETIME_V1=1 "$exe" --nolibc --bmc=true --bmc-mode=c --bmc_conc=true --bmc_fn=read_g
  --bmc_max_depth=8 --bmc_all_execs=true --bmc_output_model=true --bmc_debug=6
  --bmc-cat="$cat_model" "$source")
printf '%q ' "${cmd[@]}" >command
printf '\n' >>command
status=0
timeout 60s "${cmd[@]}" >stdout 2>stderr || status=$?
printf '%s\n' "$status" >exit-status
[[ $status == 0 ]]
{
  printf 'cerberus-pin %s\n' "$pin"
  grep '^LIFETIME ' stderr
} >lifetime.trace
printf 'Bounded trace: %s/lifetime.trace\n' "$out"
