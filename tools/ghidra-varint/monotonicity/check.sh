#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c SHA256SUMS
(cd codec && sha256sum -c SHA256SUMS)
mod=Silmaril.Machine.Ghidra.Varint.Monotonicity.Checks
lake build --wfail "+$mod"
lake env leanchecker --fresh "$mod"
echo "Fresh replay passed for $mod"
