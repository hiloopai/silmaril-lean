module

import Silmaril.Languages.Starlark.Frontend.Module.SetUpdateChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.SetUpdateChecks

open Silmaril.Languages.Starlark.Frontend.Module (runUtf8)
open Silmaril.Languages.Starlark.Frontend.Module.SetUpdateChecks

private def history (events : List Int) : String :=
  "[" ++ String.intercalate ", " (events.map toString) ++ "]"

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll (dir / "faults")
  IO.FS.writeBinFile (dir / "success.star") successSource.toUTF8
  IO.FS.writeFile (dir / "success.events") (history successEffects)
  let .ok (.ok published _) := runUtf8 successSource.toUTF8 { set := true } |
    throw (IO.userError "enabled set.update module did not publish")
  for (name, _) in expected do
    let some bytes := (published.exports.lookup name).bind (·.stringBytes?) |
      throw (IO.userError s!"no checked bytes for {name}")
    IO.FS.writeBinFile (dir / (name ++ ".bytes")) ⟨bytes⟩
  IO.FS.writeFile (dir / "globals.txt") (String.intercalate "\n" (expected.map Prod.fst))
  for item in faults do
    unless checkFault item do throw (IO.userError s!"checked fault/state mismatch: {item.name}")
    let file := fun ext => System.FilePath.mk ((dir / "faults" / item.name).toString ++ ext)
    IO.FS.writeBinFile (file ".star") item.source.toUTF8
    match item.go with
    | .sharedFault diag => IO.FS.writeFile (file ".diag") diag
    | .widerFault diag reached =>
      IO.FS.writeFile (file ".go-diag") diag
      IO.FS.writeFile (file ".go-set") reached
    | .widerSuccess value reached =>
      IO.FS.writeFile (file ".go-out") value
      IO.FS.writeFile (file ".go-set") reached
    IO.FS.writeFile (file ".events") (history item.effects)
    IO.FS.writeFile (file ".set") item.reachedText
