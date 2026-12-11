#!/usr/bin/env bash
# Offline kernel check. An optional build directory also replays both extractors.
set -euo pipefail
if (( $# > 0 )); then model=$(realpath "$1/model"); fi
cd "$(dirname "$0")"
(cd .. && sha256sum --check SHA256SUMS)
sha256sum --check snapshot.sha256
if (( $# > 0 )); then
  python3 -B ../regenerate.py
  python3 -B test_run.py "$model/run"
  python3 -B extract.py "$model"
fi
lake build --wfail +Silmaril.Machine.Ghidra.Varint.Checks +Silmaril.Machine.Ghidra.Oracle.Checks
lake env leanchecker --fresh Silmaril.Machine.Ghidra.Oracle.Checks
echo "Fresh kernel replay passed."
