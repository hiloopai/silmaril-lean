#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
(cd codec && sha256sum -c SHA256SUMS)
mod=Silmaril.Machine.Ghidra.Varint.CodecOracle.Checks
lake build --wfail "+$mod"
lake env leanchecker --fresh "$mod"
echo "Fresh replay passed for $mod"
