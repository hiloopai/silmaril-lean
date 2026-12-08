#!/usr/bin/env bash
# The proof closure needs only the pinned Lean distribution. Keep temporary
# oleans isolated from the runtime package, the root project and other checks.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../../.."
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
mkdir -p "$build"/Silmaril/{,Proofs/}Machine/BNIL/VeIR
flags=(-DautoImplicit=false -DwarningAsError=true)
compile() {
  echo "Checking $1"
  lean "${flags[@]}" -o "$build/$1.olean" "$1.lean"
}
lean --version
compile Silmaril/Machine/BNIL/Defs
for module in Core Plan Code Block Graph Config Locals Expr Memory Trace Boot Site Scope Flow \
    Translate Draft Fuel ''; do
  compile "Silmaril/Machine/BNIL/VeIR$module"
done
for module in VeIRBuilder VeIRWords VeIRMemory VeIRCFG VeIRSource VeIRWire VeIRSound Plan Code Block Path Graph Budget Source Wire Bytes TraceBounds Locals \
    Validation Trace Scope World Expr Memory Boot Prepared Action Save Load Store Flow Live \
    Branch Call Return Start Step Run Invocations Simulation Admission; do
  compile "Silmaril/Proofs/Machine/BNIL/$module"
done
compile Silmaril/Machine/BNIL/VeIR/Thms
compile Silmaril/Proofs/Machine/BNIL/Examples
lean "${flags[@]}" tools/bnil-varint/veir/Audit.lean
