#!/usr/bin/env bash
set -euo pipefail

stock=${1:?Usage: prepare.sh STOCK_CHECKOUT}
head=320420634470801a691a1a6ebd938e22324c15b3
lean_commit=67dafde474fbaf278d6d7f822068549bf6e532fa
cd "$stock"
if [[ $(git rev-parse HEAD) != "$head" ]] || ! git diff --quiet HEAD --; then
  echo "Expected a clean checkout at $head" >&2
  exit 1
fi
if [[ $(lean --githash) != "$lean_commit" ]]; then
  echo "Expected Lean commit $lean_commit" >&2
  exit 1
fi

LEAN_NUM_THREADS=8 timeout -k 10s 600s /usr/bin/time -v lake build --wfail --no-cache \
  +Silmaril.Formats.MultipartData.WideTests \
  +Silmaril.Formats.MultipartData.PathChecks \
  +Silmaril.Formats.JsonWire.Path.Checks \
  +Silmaril.Formats.JsonPathProfile.Checks \
  +Silmaril.Formats.Multipart.Jsonl.Concordance.Thms \
  +Silmaril.Formats.Multipart.Jsonl.Concordance.Capture
