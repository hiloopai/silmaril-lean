#!/usr/bin/env bash
# Opt-in: build the exact pinned checkout with the documented patch(es) first.
set -euo pipefail
branch=false
if [[ ${1:-} == --branch ]]; then
  branch=true
  shift
fi
if [[ $# != 2 ]]; then
  echo "usage: $0 [--branch] PATCHED_CERBERUS_CHECKOUT NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
checkout=$(realpath "$1")
out=$(realpath -m "$2")
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
pin=b3e11ea334e95359907d4abf9194f0e7fedc6c6a
patch="$root/tools/cerberus-bmc/typed-profile-v1.patch"
fixture="$root/tests/cerberus/fixtures/global-reader.c"
expected="$root/tests/cerberus/fixtures/global-reader-typed-v1.sexp"
install="$checkout/_build/install/default"
test "$(git -C "$checkout" rev-parse HEAD)" = "$pin"
patches=("$patch")
if $branch; then
  extra="$root/tools/cerberus-bmc/typed-branch-v1.patch"
  fixture="$root/tests/cerberus/fixtures/global-reader-branch.c"
  expected="$root/tests/cerberus/fixtures/global-reader-branch-typed-v1.sexp"
  patches+=("$extra")
  # Check sequential patches without modifying files in the built checkout.
  scratch=$(mktemp -d)
  trap 'rm -rf -- "$scratch"' EXIT
  (cd "$checkout"; cp --parents -- backend/bmc/{bmc.ml,typed_profile_export.ml} "$scratch")
  (cd "$scratch"; git apply --no-index --reverse "$extra"; git apply --no-index --reverse --check "$patch")
else
  git -C "$checkout" apply --reverse --check "$patch"
fi
git -C "$checkout" diff --cached --quiet
git -C "$checkout" diff --quiet -- . ':(exclude)backend/bmc/bmc.ml' ':(exclude)backend/bmc/typed_profile_export.ml'
test -x "$install/bin/cerberus-bmc"
mkdir -- "$out"
cp -- "$fixture" "$out/global-reader.c"
ln -s -- "$install" "$out/install"
cd -- "$out"
export CERB_INSTALL_PREFIX=./install
unset SILMARIL_BMC_TYPED_PROFILE SILMARIL_BMC_TYPED_BRANCH
if $branch; then
  export SILMARIL_BMC_TYPED_BRANCH=typed.sexp
else
  export SILMARIL_BMC_TYPED_PROFILE=typed.sexp
fi
cmd=(./install/bin/cerberus-bmc --nolibc --bmc=true --bmc-mode=c --bmc_seq=false
  --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 --bmc_all_execs=true
  --bmc_output_model=true --bmc_debug=6 --bmc-cat="$checkout/runtime/bmc/rc11.cat"
  global-reader.c)
printf '%q ' "${cmd[@]}" > command
printf '\n' >> command
sha256sum "${patches[@]}" global-reader.c "$checkout/runtime/bmc/rc11.cat" "${cmd[0]}" > inputs.sha256
timeout 45s "${cmd[@]}" > stdout 2> stderr
sha256sum typed.sexp graph_0.dot > outputs.sha256
cmp -- typed.sexp "$expected"
printf 'Typed profile capture matches the checked fixture: %s\n' "$out/typed.sexp"
