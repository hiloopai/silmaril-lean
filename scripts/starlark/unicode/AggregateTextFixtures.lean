module

import Silmaril.Languages.Starlark.Frontend.Module.AggregateTextChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.AggregateTextChecks

open Silmaril.Languages.Starlark.Lists (Value)
open Silmaril.Languages.Starlark.Frontend.Module

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll dir
  let published ← match runUtf8 aggregateTextSuccess.toUTF8 with
    | .ok (.ok published _) => pure published
    | .ok (.error error _) => throw (IO.userError s!"runtime error: {repr error}")
    | .error error => throw (IO.userError s!"intake error: {repr error}")
  IO.FS.writeFile (dir / "success.star") aggregateTextSuccess
  IO.FS.writeFile (dir / "field_audit.star") aggregateTextFieldAudit
  IO.FS.writeFile (dir / "globals.txt") (String.intercalate "\n" aggregateTextGlobals ++ "\n")
  IO.FS.writeFile (dir / "faults.txt") (String.intercalate "\n" (aggregateTextFaults.map Prod.fst) ++ "\n")
  for name in aggregateTextGlobals do
    let some bytes := (published.exports.lookup name).bind Value.stringBytes? |
      throw (IO.userError s!"no string export {name}")
    IO.FS.writeBinFile (dir / (name ++ ".bytes")) ⟨bytes⟩
  for (name, source) in aggregateTextFaults do
    IO.FS.writeFile (dir / (name ++ ".star")) source
