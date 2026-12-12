#!/bin/sh
# Run a built AArch64 differential harness natively (untrusted tooling).
#
#   sh native.sh ./harness > vectors.native.txt
#   sh native.sh ./harness --runs > fixtures.native.txt
#
# For an arm64 Linux machine, for example a VM or container on an Apple-silicon Mac: copy
# the static `harness` that `run.sh build OUTDIR` wrote, and run this script next to it. It
# hashes the binary and runs it with `--oracle native` (and `--runs` when given: the fixture
# runs instead of the cases); the vector file is on stdout.
set -eu
if [ $# -eq 2 ] && [ "$2" = --runs ]; then
  runs=--runs
elif [ $# -eq 1 ]; then
  runs=
else
  echo "usage: native.sh HARNESS [--runs]" >&2
  exit 2
fi
case "$1" in */*) ;; *) set -- "./$1" ;; esac
if command -v sha256sum >/dev/null 2>&1; then
  hash=$(sha256sum "$1" | cut -d' ' -f1)
else
  hash=$(shasum -a 256 "$1" | cut -d' ' -f1)
fi
if [ -n "$runs" ]; then
  exec "$1" --runs --oracle native --harness-sha256 "$hash"
fi
exec "$1" --oracle native --harness-sha256 "$hash"
