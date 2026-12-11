#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

# Match the public source revision, including the complete images and raw lifts.
ref=85ac37aaa59ccd5930995fd8292e90c2c942f30b
git diff --exit-code "$ref" -- \
  tools/ghidra-varint/{length.hex,codec/codec.hex} \
  Silmaril/Machine/Ghidra/Varint/{Fixture,Codec/Fixture,VexGhidra/Fixture}.lean \
  Silmaril/X86/{Basic,Flags,Semantics,Encoding,Stack,Machine,Ext8/Basic,MemEvent/Defs}.lean \
  Silmaril/X86/Ext/{Syntax,Raw,Encoding,Flags,Semantics,Machine}.lean \
  Silmaril/Machine/{RegisterFile,LittleEndian,Decoder}.lean Silmaril/Process/Memory.lean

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
