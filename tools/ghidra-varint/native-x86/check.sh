#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

# Pin the complete input bytes without needing the reference commit locally.
manifest=tools/ghidra-varint/native-x86/INPUTS.sha256
awk '/^#/ { next } NF != 2 || seen[$2]++ { bad = 1 }
     { count++ } END { exit (bad || count != 23) }' "$manifest" || {
  echo "Expected 23 distinct input paths in $manifest" >&2
  exit 1
}
sha256sum --check --strict "$manifest"

target=Silmaril.Machine.X86.SqliteVarint.Short.Thms
lake build --wfail "+$target"
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean
import Silmaril.Machine.X86.SqliteVarint.Short.Thms

open Lean Silmaril.X86.SqliteVarint in
#eval show MetaM Unit from do
  for mod in (← getEnv).header.moduleNames do
    let m := mod.toString.toLower
    if m.startsWith "silmaril." && (m.contains "oracle" || m.contains "sail" || m.contains "acl2") then
      throwError "unexpected reference dependency {mod}"
  for n in [``length_bytes, ``stack_linked, ``length_agrees, ``codec_bytes,
      ``representable, ``common_inhabited, ``execution, ``reports_unique, ``call_spec,
      ``call_iff, ``admitted, ``closed, ``threaded, ``completed, ``frame, ``roundtrip,
      ``overlong, ``pcode_equivalent, ``bridge_equivalent, ``lift_calls, ``order,
      ``common_order, ``strict_choice] do
    let axs ← collectAxioms n
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses {ax}"
    IO.println s!"{n} uses {axs.toList}"
LEAN
lake env leanchecker --fresh "$target"
lake env lean -DwarningAsError=true --run tools/ghidra-varint/native-x86/Check.lean
