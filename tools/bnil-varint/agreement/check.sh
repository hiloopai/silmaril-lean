#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
(cd ../fixtures && sha256sum --check SHA256SUMS)
lake build --wfail +Import +Silmaril.Machine.BNIL.Agreement.GetDefs +Silmaril.Machine.BNIL.Agreement.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run Link.lean
