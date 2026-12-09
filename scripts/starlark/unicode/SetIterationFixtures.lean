module

import Silmaril.Languages.Starlark.Frontend.Module.SetIterationChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.SetIterationChecks

open Silmaril.Languages.Starlark.Frontend.Module (runUtf8)
open Silmaril.Languages.Starlark.Frontend.Module.SetIterationChecks

private def history (events : List Int) : String :=
  "[" ++ String.intercalate ", " (events.map toString) ++ "]"

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll (dir / "faults")
  IO.FS.writeBinFile (dir / "success.star") successSource.toUTF8
  IO.FS.writeFile (dir / "success.events") (history successEffects)
  IO.FS.writeBinFile (dir / "shadow.star") shadowSource.toUTF8
  IO.FS.writeBinFile (dir / "shadow.bytes") shadowExpected.toUTF8
  let .ok (.ok published _) := runUtf8 successSource.toUTF8 enabled |
    throw (IO.userError "enabled set iteration module did not publish")
  for (name, _) in expected do
    let some bytes := (published.exports.lookup name).bind (·.stringBytes?) |
      throw (IO.userError s!"no checked bytes for {name}")
    IO.FS.writeBinFile (dir / (name ++ ".bytes")) ⟨bytes⟩
  IO.FS.writeFile (dir / "globals.txt") (String.intercalate "\n" (expected.map Prod.fst))
  let some frozen := frozenObservation | throw (IO.userError "frozen-set invocation did not complete")
  IO.FS.writeBinFile (dir / "frozen.bytes") frozen
  for item in faults do
    let stem := dir / "faults" / item.name
    let file := fun ext => System.FilePath.mk (stem.toString ++ ext)
    IO.FS.writeBinFile (file ".star") item.source.toUTF8
    match item.go with
    | .error message =>
      IO.FS.writeFile (file ".diag") message
      IO.FS.writeFile (file ".events") (history item.events)
    | .ok text =>
      IO.FS.writeBinFile (file ".bytes") text.toUTF8
      IO.FS.writeFile (file ".events") (history (item.events ++ [99]))
