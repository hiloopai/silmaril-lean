#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${1:?expected input.json}" "${2:?expected output.jsonl}" "${3:?expected source directory}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B "$here/emit_codec.py" "$1" "$tmp"
cp "$tmp"/{model,driver}.sail "$3/"
source "$here/../../sail/toolchain.sh"
(
    cd "$tmp"
    sail --warn-error -c -o model model.sail driver.sail
    lib="$SAIL_DIR/lib"
    cc -I"$lib" model.c "$lib"/{sail,rts,elf,sail_failure,sail_config,cJSON}.c -lgmp -lz -o model
    ./model > result.jsonl
)
cp "$tmp/result.jsonl" "$2"
