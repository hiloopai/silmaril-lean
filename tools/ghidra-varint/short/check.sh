#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c SHA256SUMS
(cd codec && sha256sum -c SHA256SUMS)
lake build --wfail +Silmaril.Machine.Ghidra.Varint.Short.Checks
lake env leanchecker --fresh Silmaril.Machine.Ghidra.Varint.Short.Thms
