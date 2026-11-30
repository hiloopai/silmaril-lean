module

public meta import Lean.Data.Json
public meta import Silmaril.Formats.Dasl.Wire.Canonical.Defs

open Lean Silmaril.Formats.Dasl

/-! Executable adapter for the DASL values emitted by the generator. -/

private meta partial def fromJson : Json → Except String (Shallow Wire.Cid)
  | .null => pure .null
  | .str value => pure (.string value)
  | .arr values => do
    let items ← values.mapM fromJson
    return .list items.size (fun index => items[index])
  | _ => throw "expected only nulls, strings and arrays"

private meta partial def toJson : Shallow Wire.Cid → Option Json
  | .null => some .null
  | .string value => some (.str value)
  | .list count items => .arr <$> (Array.ofFn (n := count) items).mapM toJson
  | _ => none

private meta def encodeFile (verify : Bool) (file : System.FilePath) : IO Unit := do
  let text ← IO.FS.readFile file
  let .ok json := Json.parse text | throw (IO.userError s!"{file}: invalid JSON")
  let .ok value := fromJson json | throw (IO.userError s!"{file}: unsupported DASL value")
  -- This adapter accepts only nulls, strings and arrays, so the canonical model
  -- has no map ordering or link checks. The model encoder avoids an implicit
  -- full parse in the general writer. Callers can request that parse explicitly.
  let model := Wire.canonicalModel value
  letI := Wire.Bounds.value model
  unless decide model.Encodable do
    throw (IO.userError s!"{file}: DASL value exceeds wire bounds")
  let bytes := model.encode.toByteArray
  if verify && (Wire.parse? bytes >>= toJson) != some json then
    throw (IO.userError s!"{file}: DASL round trip changed the value")
  IO.FS.writeBinFile (file.withExtension "dasl") bytes

public meta def main (files : List String) : IO Unit := do
  let (verify, files) := match files with
    | "--verify" :: rest => (true, rest)
    | rest => (false, rest)
  if files.isEmpty then
    throw (IO.userError "usage: ValueWire [--verify] FILE.value.json ...")
  for file in files do
    encodeFile verify file
  if verify then IO.println s!"DASL wire round trip passed for {files.length} values"
  else IO.println s!"Wrote DASL wire for {files.length} values"
