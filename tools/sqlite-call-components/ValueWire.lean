module

public meta import Lean.Data.Json
public meta import Silmaril.Formats.Dasl.Wire.Defs

open Lean Silmaril.Formats.Dasl

/-! Executable adapter for the array-and-string DASL values emitted by the generator. -/

private meta partial def fromJson : Json → Except String (Shallow Wire.Cid)
  | .str value => pure (.string value)
  | .arr values => do
    let items ← values.mapM fromJson
    return .list items.size (fun index => items[index])
  | _ => throw "expected only strings and arrays"

private meta partial def toJson : Shallow Wire.Cid → Option Json
  | .string value => some (.str value)
  | .list count items => .arr <$> (Array.ofFn (n := count) items).mapM toJson
  | _ => none

private meta def encodeFile (file : System.FilePath) : IO Unit := do
  let text ← IO.FS.readFile file
  let .ok json := Json.parse text | throw (IO.userError s!"{file}: invalid JSON")
  let .ok value := fromJson json | throw (IO.userError s!"{file}: unsupported DASL value")
  let some bytes := Wire.render? value | throw (IO.userError s!"{file}: DASL writer rejected value")
  unless (Wire.parse? bytes >>= toJson) == some json do
    throw (IO.userError s!"{file}: DASL round trip changed the value")
  IO.FS.writeBinFile (file.withExtension "dasl") bytes

public meta def main (files : List String) : IO Unit := do
  if files.isEmpty then
    throw (IO.userError "usage: ValueWire FILE.value.json ...")
  for file in files do
    encodeFile file
  IO.println s!"DASL wire round trip passed for {files.length} values"
