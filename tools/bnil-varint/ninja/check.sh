#!/usr/bin/env bash
# Build the frontend, both backend proofs and the actual importer in isolation.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
(cd ../fixtures && sha256sum --check SHA256SUMS)
lean --version
lake build --wfail +NinjaSound
flags=(-DautoImplicit=false -DwarningAsError=true)
lake env lean "${flags[@]}" Audit.lean
lake env lean "${flags[@]}" --run Test.lean
