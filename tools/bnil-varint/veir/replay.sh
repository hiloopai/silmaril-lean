#!/usr/bin/env bash
# See ../fixtures/PROVENANCE.md for the public pins and fixture provenance.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
here=$(cd "$(dirname "$0")" && pwd)
pin=e1680c0413286d7d85b54c48359bd498d6b6bbf1
checkout=${VEIR_ROOT:-/tmp/veir-tools}

if [[ ${1:-} == --bootstrap ]]; then
  shift
  if [[ ! -d $checkout ]]; then
    git clone --no-checkout https://github.com/opencompl/veir.git "$checkout"
    git -C "$checkout" checkout --detach "$pin"
  fi
fi
if (( $# )); then
  echo 'usage: replay.sh [--bootstrap]' >&2
  exit 2
fi
if [[ $(git -C "$checkout" rev-parse HEAD) != "$pin" ]] || ! git -C "$checkout" diff --quiet HEAD; then
  echo "Set VEIR_ROOT to a clean VeIR checkout at $pin or use --bootstrap with an unused directory." >&2
  exit 1
fi

(cd "$here/../fixtures" && sha256sum --check SHA256SUMS)
(cd "$checkout" && lake -q build veir-interpret)
veir=$(realpath "$checkout/.lake/build/bin/veir-interpret")
cd "$here"
lake -q --wfail build
python3 -B compare.py "$veir"
