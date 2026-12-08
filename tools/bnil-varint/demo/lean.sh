#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

# Use the isolated BNIL package. Its only dependency is the pinned Lean toolchain.
lake build -q --wfail BNIL
exec lake env lean -DautoImplicit=false -DwarningAsError=true --run demo/Demo.lean
