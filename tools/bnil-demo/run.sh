#!/bin/bash
set -euo pipefail

case ${1-} in
  '') external=false ;;
  --external) external=true; shift ;;
  *) printf 'Usage: %s [--external]\n' "$0" >&2; exit 2 ;;
esac
if (( $# != 0 )); then
  printf 'Usage: %s [--external]\n' "$0" >&2
  exit 2
fi

cd -- "${BASH_SOURCE[0]%/*}"
if ! build_log=$(lake build --wfail 2>&1); then
  printf '%s\n' "$build_log" >&2
  exit 1
fi
.lake/build/bin/bnil-demo ../bnil-varint/fixtures
printf '\n4. Live soundness signatures and axiom audit\n'
lake env lean -DautoImplicit=false -DwarningAsError=true Verify.lean

if [[ $external == true ]]; then
  if ! command -v "${SAIL_BIN:-sail}" >/dev/null ||
     ! command -v "${VEIR_BIN:-veir-interpret}" >/dev/null; then
    printf '\nExternal replay requires Sail 0.20.0 and veir-interpret on PATH or in SAIL_BIN and VEIR_BIN.\n' >&2
    exit 1
  fi
  printf '\nExternal replay\n'
  exec ../bnil-varint/replay.sh
fi
