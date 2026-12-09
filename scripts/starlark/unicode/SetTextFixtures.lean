module

import Silmaril.Languages.Starlark.Frontend.Module.SetTextChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.SetTextChecks

open Silmaril.Languages.Starlark.Frontend.Module (runUtf8)
open Silmaril.Languages.Starlark.Frontend.Module.SetTextChecks

/-- Save the exact checked source bytes and its rendered string exports. -/
public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll (dir / "faults")
  IO.FS.writeBinFile (dir / "success.star") successSource.toUTF8
  IO.FS.writeBinFile (dir / "shadow.star") shadowSource.toUTF8
  let .ok (.ok published _) := runUtf8 successSource.toUTF8 enabled |
    throw (IO.userError "enabled set text module did not publish")
  for (name, _) in expected do
    let some bytes := (published.exports.lookup name).bind (·.stringBytes?) |
      throw (IO.userError s!"no checked bytes for {name}")
    IO.FS.writeBinFile (dir / (name ++ ".bytes")) ⟨bytes⟩
  IO.FS.writeFile (dir / "globals.txt") (String.intercalate "\n" (expected.map Prod.fst))
  for item in faults do
    let dir := dir / "faults"
    IO.FS.writeBinFile (dir / (item.name ++ ".star")) item.source.toUTF8
    match item.go with
    | .error message => IO.FS.writeFile (dir / (item.name ++ ".diag")) message
    | .ok text => IO.FS.writeBinFile (dir / (item.name ++ ".bytes")) text.toUTF8
