#!/usr/bin/env bash
# Differentially execute BNIL, SailIR and the emitted Sail C model.
set -euo pipefail
cd "$(dirname "$0")"
sail=$(realpath "$(command -v "${SAIL_BIN:-sail}")")
cc=$(realpath "$(command -v "${CC:-gcc}")")
version=$("$sail" --version)
[[ $version == 'Sail 0.20.0' || $version == 'Sail 0.20.0 ('* ]] || {
  echo "Expected Sail 0.20.0, got $version" >&2
  exit 1
}
lib=$("$sail" --dir)/lib
(cd fixtures && sha256sum --check SHA256SUMS)
lake build --wfail +Import +Silmaril.Machine.BNIL.Sail
out=$(mktemp -d "${BNIL_ARTIFACT_DIR:-${TMPDIR:-/tmp}}/bnil-sail.XXXXXXXX")
out=$(realpath "$out")
if [[ -z ${BNIL_ARTIFACT_DIR:-} ]]; then
  trap 'rm -rf "$out"' EXIT
else
  printf 'Replay artifacts at %s\n' "$out"
fi
lake env lean -DautoImplicit=false -DwarningAsError=true --run SailReplay.lean "$out"
cd "$out"
"$cc" -std=gnu11 -O2 -I"$lib" -c "$lib"/{sail,rts,elf,sail_failure}.c
for source in *.sail; do
  name=${source%.sail}
  "$sail" --no-color -c -o model "$source"
  "$cc" -std=gnu11 -O2 -I"$lib" model.c sail.o rts.o elf.o sail_failure.o -o model -lgmp -lz
  status=0
  timeout 60 ./model >"$name.stdout" 2>"$name.stderr" || status=$?
  diff -u "$name.csv" "$name.stdout"
  if [[ -f "$name.trap" ]]; then
    diff -u "$name.trap" "$name.stderr"
    [[ $status == 1 ]] || { echo "$name: expected exit 1, got $status" >&2; exit 1; }
    printf '%s: %s\n' "$name" "$(cat "$name.trap")"
  else
    [[ $status == 0 && ! -s "$name.stderr" ]] || { cat "$name.stderr" >&2; exit 1; }
    printf '%s: trials=%s, events=%s\n' "$name" \
      "$(grep -c '^trial,' "$name.csv")" "$(grep -c '^event,' "$name.csv")"
  fi
done
