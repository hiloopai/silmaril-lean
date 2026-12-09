module

import Silmaril.Languages.Starlark.Frontend.Module.AggregateFieldChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.AggregateFieldChecks

open Silmaril.Languages.Starlark.Lists (Value)
open Silmaril.Languages.Starlark.Frontend.Module

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll dir
  let published ← match runUtf8 aggregateFieldSuccess.toUTF8 with
    | .ok (.ok published _) => pure published
    | .ok (.error error _) => throw (IO.userError s!"runtime error: {repr error}")
    | .error error => throw (IO.userError s!"intake error: {repr error}")
  IO.FS.writeFile (dir / "success.star") aggregateFieldSuccess
  IO.FS.writeFile (dir / "globals.txt") (String.intercalate "\n" (aggregateFieldValues.map Prod.fst) ++ "\n")
  for (name, _) in aggregateFieldValues do
    let some bytes := (published.exports.lookup name).bind Value.stringBytes? |
      throw (IO.userError s!"no string export {name}")
    IO.FS.writeBinFile (dir / (name ++ ".bytes")) ⟨bytes⟩
  let faults ← IO.FS.Handle.mk (dir / "faults.txt") .write
  for item in aggregateFieldFaults do
    IO.FS.writeFile (dir / (item.name ++ ".star")) item.source
    match item.go with
    | .error message => faults.putStrLn s!"{item.name}\t{message}"
    | .ok output =>
      IO.FS.writeBinFile (dir / (item.name ++ ".go-expected")) output.toUTF8
      faults.putStrLn item.name
