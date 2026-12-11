#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
(cd codec && sha256sum -c SHA256SUMS)
mod=Silmaril.Machine.Ghidra.Varint.CodecOracle.Checks
lake build --wfail "+$mod"
# Re-elaborate the included hex text even when the Lake module cache is warm.
lake env lean -DwarningAsError=true -R ../.. ../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Image.lean
lake env leanchecker --fresh "$mod"
echo "Fresh replay passed for $mod"
