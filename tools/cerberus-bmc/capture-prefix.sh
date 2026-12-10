#!/usr/bin/env bash
# Use a new source tree even when the supplied local git mirror is dirty.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../.." && pwd)
pin=b3e11ea334e95359907d4abf9194f0e7fedc6c6a
mirror=${1:?local Cerberus checkout}
mode=${3:-}
[[ -z $mode || $mode == --model ]] || exit 2
mkdir -- "${2:?new output directory}"
out=$(realpath "$2")
src=$out/src
mkdir "$src"
git -C "$mirror" archive "$pin" | tar -x -C "$src"
cd "$root/tools/cerberus-bmc"
for overlay in typed-profile typed-branch preexec-skeleton preexec-provenance preexec-guard prefix; do
  patch=$overlay-v1.patch
  sha256sum "$patch" >>"$out/patches.sha256"
  (cd "$src"; git apply --no-index "$root/tools/cerberus-bmc/$patch")
done
if [[ $mode == --model ]]; then
  sha256sum prefix-model-v1.patch >"$out/model-patch.sha256"
  (cd "$src"; git apply --no-index "$root/tools/cerberus-bmc/prefix-model-v1.patch")
fi
cd "$out"
opam list --installed --short --columns=name,version > versions
make -C src PROFILE=release cerberus-bmc >build.log 2>&1
install=$src/_build/install/default
(cd "$install" && find -L lib/cerberus-lib/runtime -type f -print0 |
  sort -z | xargs -0 sha256sum) > runtime.sha256
ldd "$install/bin/cerberus-bmc" | awk '/=> \//{print $3} /^[[:space:]]*\/.*ld-linux/{print $1}' |
  while read -r lib; do (cd "$(dirname "$lib")"; sha256sum "$(basename "$lib")"); done > shared.sha256
grep -q ' libz3.so$' shared.sha256
for run in first repeat; do
  mkdir "$run"
  (
    cd "$run"
    cp "$root/tests/cerberus/fixtures/global-reader-branch.c" global-reader.c
    ln -s "$install" install
    sha256sum global-reader.c ../src/runtime/bmc/rc11.cat install/bin/cerberus-bmc >inputs.sha256
    extra=()
    if [[ $mode == --model ]]; then
      cat /proc/sys/kernel/random/uuid >sample.id
      extra+=("SILMARIL_BMC_SAMPLE_ID=$(cat sample.id)")
    fi
    timeout 45s env -i "${extra[@]}" PATH="$PATH" LC_ALL=C LD_LIBRARY_PATH="${LD_LIBRARY_PATH:-}" \
      CERB_INSTALL_PREFIX=./install SILMARIL_BMC_TYPED_BRANCH=typed.sexp \
      SILMARIL_BMC_SKELETON_V1=skeleton.sexp SILMARIL_BMC_PROVENANCE_V1=provenance.sexp \
      SILMARIL_BMC_GUARD_V1=guard.sexp SILMARIL_BMC_PREFIX_V1=prefix.sexp \
      ./install/bin/cerberus-bmc --nolibc --bmc=true --bmc-mode=c --bmc_seq=false \
      --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 --bmc_all_execs=true \
      --bmc_output_model=true --bmc_debug=6 --bmc-cat=../src/runtime/bmc/rc11.cat global-reader.c \
      >stdout 2>stderr
    if [[ $mode == --model ]]; then
      cmp stage.id sample.id
      sha256sum sample.id stage.id model.sexp generic.txt installed.txt interpretation.txt >model.sha256
    fi
    grep -q '^Done extracting executions' stdout
    test -s graph_0.dot
    tail -1 prefix.sexp | grep -q '^(before_mk_preexec '
    sha256sum prefix.sexp typed.sexp provenance.sexp skeleton.sexp guard.sexp >outputs.sha256
  )
done
for f in prefix typed provenance skeleton guard; do
  cmp first/$f.sexp repeat/$f.sexp
  expected=$root/tests/cerberus/fixtures/prefix-v1/$f.sexp.gz
  gzip -dc "$expected" | cmp first/$f.sexp -
done
fixture=$root/tests/cerberus/fixtures/prefix-v1
cmp patches.sha256 "$fixture/patches.sha256"
cmp runtime.sha256 "$fixture/runtime.sha256"
cmp first/outputs.sha256 "$fixture/outputs.sha256"
if [[ $mode == --model ]]; then
  for f in generic.txt installed.txt interpretation.txt; do cmp "first/$f" "repeat/$f"; done
  # Keep both originals. Compare the model records modulo the process nonce only.
  compare_model() {
    local x=$1 y=$2
    local id1 id2
    id1=$(cat "$x/sample.id")
    id2=$(cat "$y/sample.id")
    [[ $id1 != "$id2" && $id1 =~ ^[0-9a-f-]{36}$ && $id2 =~ ^[0-9a-f-]{36}$ ]]
    grep -Fq "$id1" "$x/model.sexp"
    cmp <(sed "s/$id1/$id2/g" "$x/model.sexp") "$y/model.sexp"
  }
  compare_model first repeat
  recorded=$root/tests/cerberus/fixtures/prefix-model-v1
  compare_model first "$recorded"
  cmp model-patch.sha256 "$recorded/model-patch.sha256"
  cmp versions "$fixture/versions"
  cmp shared.sha256 "$fixture/shared.sha256"
  cmp <(head -2 first/inputs.sha256) <(head -2 "$recorded/inputs.sha256")
  cmp "$recorded/stage.id" "$recorded/sample.id"
  for run in first repeat; do gzip -dc "$fixture/stderr.gz" | cmp "$run/stderr" -; done
  for f in generic.txt installed.txt interpretation.txt; do
    gzip -dc "$recorded/$f.gz" | cmp "first/$f" -
  done
  {
    (cd "$recorded"; sha256sum sample.id stage.id model.sexp)
    (cd first; sha256sum generic.txt installed.txt interpretation.txt)
  } | cmp "$recorded/model.sha256" -
fi
echo 'Both complete captures agree.'
