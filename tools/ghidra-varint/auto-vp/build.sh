#!/bin/sh
set -eu
cd "$(dirname "$0")/../../.."
export LEAN_PATH="${1:?provide absolute build directory}"
for mod in Codec/Memory Codec/PCode VexGhidra/Vex VexGhidra/AutoVP/Defs VexGhidra/AutoVP/PCode VexGhidra/AutoVP/Step VexGhidra/Calls/Defs VexGhidra/AutoCalls/Defs VexGhidra/AutoCalls/Flat VexGhidra/AutoVPIO/Defs; do
  path=Silmaril/Machine/Ghidra/Varint/$mod
  mkdir -p "$(dirname "$LEAN_PATH/$path")"
  lean -DautoImplicit=false -DwarningAsError=true -o "$LEAN_PATH/$path.olean" "$path.lean"
done
