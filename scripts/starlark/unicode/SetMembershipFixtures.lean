module

import Silmaril.Languages.Starlark.Frontend.Module.SetMembershipChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.SetMembershipChecks

open Silmaril.Languages.Starlark.Frontend.Module (runUtf8)
open Silmaril.Languages.Starlark.Frontend.Module.SetMembershipChecks

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll (dir / "faults")
  IO.FS.writeBinFile (dir / "success.star") successSource.toUTF8
  IO.FS.writeBinFile (dir / "shadow.star") shadowSource.toUTF8
  IO.FS.writeBinFile (dir / "shadow.bytes") shadowExpected.toUTF8
  let .ok (.ok published _) := runUtf8 successSource.toUTF8 enabled |
    throw (IO.userError "enabled set membership module did not publish")
  for (name, _) in expected do
    let some bytes := (published.exports.lookup name).bind (·.stringBytes?) |
      throw (IO.userError s!"no checked bytes for {name}")
    IO.FS.writeBinFile (dir / (name ++ ".bytes")) ⟨bytes⟩
  IO.FS.writeFile (dir / "globals.txt") (String.intercalate "\n" (expected.map Prod.fst))
  for item in faults do
    let stem := dir / "faults" / item.name
    let file := fun ext => System.FilePath.mk (stem.toString ++ ext)
    IO.FS.writeBinFile (file ".star") item.source.toUTF8
    IO.FS.writeFile (file ".events") ("[" ++ String.intercalate ", " (item.events.map toString) ++ "]")
    match item.kind with
    | .profile => IO.FS.writeFile (file ".profile") "checked-only key restriction\n"
    | _ => pure ()
    match item.go with
    | .error message => IO.FS.writeFile (file ".diag") message
    | .ok text => IO.FS.writeBinFile (file ".bytes") text.toUTF8
