#!/usr/bin/env bash
# Requires the pinned Lean toolchain, wasm-tools, and wasmtime-py.
# With a new output directory as argument, keep the tested standalone demo.
set -euo pipefail
if (( $# > 1 )); then
  echo "usage: $0 [new-output-directory]" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cat >"$tmp/EmitDemo.lean" <<'LEAN'
module

public meta import Lean.Data.Json
public meta import Silmaril.Wasm.Component.ForthEngine.Emit
public meta import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
public meta import Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes
public meta import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs
public meta import Silmaril.Wasm.Execution.ForthEngine.Source.Defs

open Silmaril.Wasm.Execution.ForthEngine Silmaril.Wasm.ForthEngineComponent
open Lean (Json toJson)

-- Interleave descriptors from the two dictionaries. Core import names
-- can differ from both Forth words and component import names.
meta def words : Words.Table :=
  Providers.table.take 1 ++ [⟨"calls", "Demo/Counter", "next!", ⟨0, 1⟩⟩] ++ Providers.table.drop 1

meta def program (p : Source.Resident) : Json := Json.mkObj [
  ("entry", toJson p.entry.toNat),
  ("names", Json.mkObj (p.directory.toList.map fun (n, i) => (n, toJson i))),
  ("code", toJson (p.code.map fun (op, imm) => [op.toNat, imm.toNat]))]

meta def emit (out : System.FilePath) (name : String) (b : Bounds)
    (ws : Words.Table := []) (registered : Bool := false) (pages : Option Nat := none) : IO Unit := do
  let core ← IO.ofExcept (Module.emit b ws registered pages)
  let component ← IO.ofExcept (wrap ws registered core)
  if (wrap ws (!registered) core).isOk then
    throw (IO.userError "wrapper accepted the wrong registration mode")
  if let d :: ds := ws then
    let wrong := { d with sig.inputs := d.sig.inputs + 1 }
    for table in [ws.reverse, wrong :: ds, { d with sig.inputs := 2^31 } :: ds] do
      if (wrap table registered core).isOk then
        throw (IO.userError "wrapper accepted incompatible word declarations")
  IO.FS.writeBinFile (out / (name ++ ".wasm")) component

public meta def main (args : List String) : IO Unit := do
  let [dest, src] := args | throw (IO.userError "expected output directory and Forth source")
  let out : System.FilePath := dest
  unless providers words = [("dict-0", "dict"), ("dict-1", "Demo/Counter")] do
    throw (IO.userError "unexpected component import order")
  IO.FS.writeBinFile (out / "signed.wasm") (Providers.bytes .signed)
  IO.FS.writeBinFile (out / "unsigned.wasm") (Providers.bytes .unsigned)
  let text ← IO.FS.readFile src
  let code ← IO.ofExcept ((Source.compile words text).mapError reprStr)
  IO.FS.writeFile (out / "resident.json") (program code).compress
  emit out "growing" .growing
  emit out "capped" .growing [] false (some 1)
  emit out "bounded" ⟨2, 2, 1⟩
  emit out "linked" .growing words
  emit out "registered" .growing words true (some 1)
LEAN

(
  cd "$here/../../.."
  engine=Silmaril.Wasm.Execution.ForthEngine
  lake build --wfail +Silmaril.Wasm.Component.ForthEngine.Emit +"$engine.Module.Build.Defs" \
    +"$engine.Source.Defs" +"$engine.Providers.Defs" +"$engine.Providers.Bytes"
  lake env lean -DwarningAsError=true --run "$tmp/EmitDemo.lean" "$tmp" "$here/resident.fth"
)
wasm-tools parse "$here/counter.wat" -o "$tmp/counter.wasm"
for file in "$tmp"/*.wasm; do
  wasm-tools validate "$file"
done
python3 "$here/check.py" "$tmp"

if (( $# == 1 )); then
  mkdir -- "$1"
  cp "$tmp"/*.wasm "$tmp/resident.json" "$here"/{check.py,counter.wat,resident.fth} "$1/"
fi
