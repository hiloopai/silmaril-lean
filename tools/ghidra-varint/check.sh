#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake build --wfail +Silmaril.Machine.Ghidra.Varint.Checks
