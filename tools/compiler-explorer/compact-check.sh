#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
LAKE="${LAKE:-lake}"
"$LAKE" build --wfail Silmaril.Compiler.C.Compact.Toolkit.Defs \
  Silmaril.Compiler.C.Compact.Flow.Examples Silmaril.Compiler.C.Compact.Flow.Thms \
  Silmaril.Compiler.C.Flow.Thms CompilesToExamples.CompactLayout.Checks \
  +tests.cerberus.CompactCScalars +tests.cerberus.CompactTemplate
"$LAKE" env lean -DautoImplicit=false -DwarningAsError=true --run tools/compiler-explorer/compact_examples.lean
"$LAKE" env lean -DautoImplicit=false -DwarningAsError=true --run tests/cerberus/CompactCScalars.lean
echo "Axiom inventory for review (informational):"
"$LAKE" env lean -DautoImplicit=false -DwarningAsError=true tools/compiler-explorer/compact_audit.lean
for module in Silmaril.Proofs.Compiler.C.Flow Silmaril.Proofs.Compiler.C.CompactFlow \
  Silmaril.Proofs.Compiler.C.CompactLayout CompilesToExamples.CompactLayout.Checks \
  Silmaril.Proofs.Compiler.C.CompactScalar.Integer Silmaril.Proofs.Compiler.C.CompactScalar.Flow \
  Silmaril.Proofs.Compiler.C.CompactScalar.Typed \
  Silmaril.Proofs.Compiler.C.CompactTemplate; do
  SILMARIL_REPLAY_MODULE="$module" LEAN_NUM_THREADS=1 timeout 1200 \
    "$LAKE" env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done

LAKE="$LAKE" examples/compiles-to/compact-layout-scalar/check.sh
