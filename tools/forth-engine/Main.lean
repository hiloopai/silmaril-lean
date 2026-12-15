module

import Lean.Data.Json
import Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Defs
import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
import Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes
import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs
import Silmaril.Wasm.Execution.ForthEngine.Source.Defs
meta import Lean.Data.Json
meta import Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes
meta import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Source.Defs

/-! JSON-lines adapter for the checked Wasm emitter and resident Forth compiler. -/

open Lean (Json toJson)
open Silmaril.Wasm.Execution.ForthEngine

private def readBound (bounds : Json) (field : String) : Except String Cell := do
  let n := (← bounds.getObjValAs? (Option Nat) field).getD maxSlots.toNat
  if n > maxSlots.toNat then throw s!"{field} exceeds the memory32 slot limit"
  return BitVec.ofNat 32 n

private def readWord (w : Json) : Except String Words.Descriptor := do
  let sig ← w.getObjVal? "sig"
  let inputs ← sig.getObjValAs? Nat "inputs"
  let outputs ← sig.getObjValAs? Nat "outputs"
  -- Check before the emitter expands the types. V8 limits both arities.
  if inputs > 1000 || outputs > 1000 then throw "Node host arity limit is 1000"
  return {
    name := ← w.getObjValAs? String "name"
    moduleName := ← w.getObjValAs? String "moduleName"
    exportName := ← w.getObjValAs? String "exportName"
    sig := ⟨inputs, outputs⟩
  }

private def bytesJson (bytes : ByteArray) : Json := toJson (bytes.data.map UInt8.toNat)

private def pairs (code : List InstrPair) : Json :=
  toJson (code.toArray.map fun (op, imm) => (op.toNat, imm.toNat))

private def readResident (r : Json) : Except String Source.Resident := do
  let code ← r.getObjValAs? (Array (Nat × Nat)) "code"
  let directory ← r.getObjValAs? Source.Directory "directory"
  let cells := code.map fun (op, imm) => (BitVec.ofNat 32 op, BitVec.ofNat 32 imm)
  return ⟨cells.toList, directory⟩

private def provider (bytes : ByteArray) (ws : Words.Table) : Json :=
  let words := ws.map fun w => Json.mkObj [
    ("name", toJson w.name), ("moduleName", toJson w.moduleName),
    ("exportName", toJson w.exportName), ("sig", Json.mkObj [
      ("inputs", toJson w.sig.inputs), ("outputs", toJson w.sig.outputs)])]
  Json.mkObj [("bytes", bytesJson bytes), ("words", toJson words)]

private def request (j : Json) : Except String Json := do
  let action ← j.getObjValAs? String "action"
  if action == "device" then
    let cells ← j.getObjValAs? Nat "cells"
    return provider (← Device.emit cells) Device.table
  if action == "dict" then
    let signed ← j.getObjValAs? Bool "signed"
    return provider (Providers.bytes (if signed then .signed else .unsigned)) Providers.table
  let b ← j.getObjVal? "bounds"
  let bounds : Bounds := ⟨← readBound b "code", ← readBound b "data", ← readBound b "returns"⟩
  let words ← (← j.getObjValAs? (List Json) "words").mapM readWord
  match action with
  | "emit" =>
    let registered ← j.getObjValAs? Bool "registered"
    let pages ← j.getObjValAs? (Option Nat) "maxPages"
    return bytesJson (← Module.emit bounds words registered pages)
  | "compile" =>
    let text ← j.getObjValAs? String "text"
    let p ← (Source.compile words text bounds.code.toNat).mapError reprStr
    return Json.mkObj [("entry", toJson p.entry.toNat), ("code", pairs p.code),
      ("directory", toJson p.directory)]
  | "extend" =>
    let r ← readResident (← j.getObjVal? "base")
    let text ← j.getObjValAs? String "text"
    let x ← (r.extend words text bounds.code.toNat).mapError reprStr
    -- The caller already has the unchanged code prefix.
    return Json.mkObj [("entry", toJson x.entry.toNat), ("delta", pairs x.delta),
      ("directory", toJson x.resident.directory)]
  | _ => throw "Unknown request"

public def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := match Json.parse line >>= request with
      | .ok val => Json.mkObj [("ok", val)]
      | .error msg => Json.mkObj [("error", toJson msg)]
    output.putStrLn result.compress
    output.flush
