#!/usr/bin/env bash
# The exact pinned checkout must already be built with global-execution-v1.patch.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo "usage: $0 PATCHED_CERBERUS_CHECKOUT NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
checkout=$(realpath "$1")
out=$(realpath -m "$2")
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
pin=b3e11ea334e95359907d4abf9194f0e7fedc6c6a
patch="$root/tools/cerberus-bmc/global-execution-v1.patch"
fixtures="$root/tests/cerberus/fixtures"
install="$checkout/_build/install/default"
cat_file="$checkout/runtime/bmc/rc11.cat"
test "$(git -C "$checkout" rev-parse HEAD)" = "$pin"
git -C "$checkout" apply --reverse --check "$patch"
git -C "$checkout" diff --cached --quiet
git -C "$checkout" diff --quiet -- . ':(exclude)backend/bmc/bmc_conc.ml'
test -x "$install/bin/cerberus-bmc"
mkdir -- "$out"
for fixture in global-reader global-reader-branch; do (
  mkdir -- "$out/$fixture"
  cd -- "$out/$fixture"
  cp -- "$fixtures/$fixture.c" global-reader.c
  ln -s -- "$install" install
  export CERB_INSTALL_PREFIX=./install SILMARIL_BMC_EXECUTION_V1=execution.jsonl
  cmd=(./install/bin/cerberus-bmc --nolibc --bmc=true --bmc-mode=c --bmc_seq=false
    --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 --bmc_all_execs=true
    --bmc_output_model=true --bmc_debug=6 --bmc-cat="$cat_file" global-reader.c)
  printf '%q ' "${cmd[@]}" > command
  printf '\n' >> command
  sha256sum "$patch" global-reader.c "$cat_file" "${cmd[0]}" > inputs.sha256
  status=0
  timeout 45s "${cmd[@]}" > stdout 2> stderr || status=$?
  printf '%s\n' "$status" > exit-status
  test "$status" = 0
  grep -Fx '# consistent executions: 1' stdout
  grep -Fx '# executions with races: 0' stdout
  grep -Fx 'No errors found. :)' stdout
  sha256sum execution.jsonl graph_0.dot > outputs.sha256
  cmp -- execution.jsonl "$fixtures/$fixture-execution-v1.jsonl"
)
done
