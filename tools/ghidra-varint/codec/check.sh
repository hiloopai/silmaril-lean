#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c SHA256SUMS
(cd codec && sha256sum -c SHA256SUMS)
lake build --wfail +Silmaril.Machine.Ghidra.Varint.Checks +Silmaril.Machine.Ghidra.Varint.Codec.Checks
lake env lean -DwarningAsError=true --run codec/Replay.lean "$@"
