#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
(cd ../fixtures && sha256sum --check SHA256SUMS)
lake build --wfail +integration.Bridge
flags=(-DautoImplicit=false -DwarningAsError=true)
lake env lean "${flags[@]}" Audit.lean
lake env lean "${flags[@]}" --run Replay.lean
