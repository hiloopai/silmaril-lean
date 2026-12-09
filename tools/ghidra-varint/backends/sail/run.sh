#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${1:?expected input.json}" "${2:?expected output.jsonl}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B "$here/emit.py" "$1" "$tmp"
source "$here/toolchain.sh"
(
    cd "$tmp"
    sail --warn-error -c -o model model.sail driver.sail
    lib="$SAIL_DIR/lib"
    cc -I"$lib" model.c "$lib"/{sail,rts,elf,sail_failure,sail_config,cJSON}.c -lgmp -lz -o model
    ./model > result.jsonl
)
cp "$tmp/result.jsonl" "$2"
if [[ -n ${3:-} ]]; then
    cp "$tmp"/{model,driver}.sail "$3/"
fi
