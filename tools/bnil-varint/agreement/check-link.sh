#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(cd ../fixtures && sha256sum --check SHA256SUMS)
lake build --wfail +Import +Silmaril.Machine.BNIL.Agreement.Fixtures
lake env lean -DautoImplicit=false -DwarningAsError=true --run Link.lean
