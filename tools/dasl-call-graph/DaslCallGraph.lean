module

import Lean.Data.Json
import Silmaril.Formats.Dasl.CallGraph.Defs
meta import Silmaril.Formats.Dasl.CallGraph.Defs

open Lean (Json)
open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.CallGraph

private def fromJson : Json → Option (Shallow Wire.Cid)
  | .str text => some (.string text)
  | .arr values => do
    let children ← values.attach.mapM fun ⟨item, _⟩ => fromJson item
    return Encode.list.encode children.toList
  | _ => none
termination_by value => sizeOf value
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  simp_wf
  omega

private def toJson : Shallow Wire.Cid → Option Json
  | .string text => some (.str text)
  | .list _ children => do
    let values ← (List.ofFn fun i => toJson (children i)).mapM id
    return .arr values.toArray
  | _ => none
termination_by structural tree => tree

private def require {α : Type} (value : Option α) (message : String) : IO α :=
  match value with
  | some result => pure result
  | none => throw (IO.userError message)

private def readJsonGraph (path : System.FilePath) : IO CheckedGraph := do
  let input ← IO.FS.readFile path
  let json ← IO.ofExcept (Json.parse input)
  require ((fromJson json).bind fromDasl?) s!"{path}: invalid v1 call-graph JSON"

private def readWireGraph (path : System.FilePath) : IO CheckedGraph := do
  let input ← IO.FS.readBinFile path
  require (wireDecode? input) s!"{path}: invalid canonical DASL v1 call graph"

public def main : List String → IO Unit
  | ["encode", input, output] => do
    let graph ← readJsonGraph input
    let bytes ← require (wireEncode? graph) "call graph exceeds DASL wire bounds"
    IO.FS.writeBinFile output bytes
  | ["decode", input, output] => do
    let graph ← readWireGraph input
    let json ← require (toJson (toDasl graph)) "call graph is outside the JSON exchange shape"
    IO.FS.writeFile output (json.compress ++ "\n")
  | ["verify", expected, input] => do
    let expectedGraph ← readJsonGraph expected
    let actualGraph ← readWireGraph input
    if actualGraph.val ≠ expectedGraph.val then
      throw (IO.userError s!"{input}: decoded call graph differs from {expected}")
  | _ => throw (IO.userError
    "usage: dasl-call-graph encode IN.json OUT.dasl | decode IN.dasl OUT.json | verify EXPECTED.json IN.dasl")
