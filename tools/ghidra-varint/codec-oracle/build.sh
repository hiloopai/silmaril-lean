#!/usr/bin/env bash
# Reuse one public oracle revision entirely outside the checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(realpath -m "${1:?expected a new directory outside the checkout}")
case "$work/" in "$root/"*) echo "Use an external directory" >&2; exit 2;; esac
pin=4bdb186908d2bbca526f429e9b798ff166cca0b0
cd "$root"
git cat-file -e "$pin^{commit}" || git fetch --no-tags origin "$pin"
mkdir "$work"
git archive "$pin" tools/ghidra-varint/{oracle,length.hex} | tar xf - -C "$work"
"$work/tools/ghidra-varint/oracle/build.sh" "$work/build"
"$here/replay.sh" "$work"
