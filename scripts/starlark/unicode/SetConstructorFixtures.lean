module

import Silmaril.Languages.Starlark.Frontend.Module.SetConstructorChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.SetConstructorChecks

open Silmaril.Languages.Starlark.Frontend.Module (runUtf8)
open Silmaril.Languages.Starlark.Frontend.Module.SetConstructorChecks

/-- Save the exact source bytes checked on the Lean side and the individual
member observations for execution by the pinned Go oracle. -/
public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll (dir / "faults")
  IO.FS.writeBinFile (dir / "success.star") successSource.toUTF8
  IO.FS.writeBinFile (dir / "shadow.star") shadowSource.toUTF8
  let .ok (.ok published state) := runUtf8 successSource.toUTF8 enabled |
    throw (IO.userError "enabled constructor module did not publish")
  for (name, _) in members do
    let some observed := published.exports.lookup name >>= observe state.heap |
      throw (IO.userError s!"no ordered member observation for {name}")
    IO.FS.writeFile (dir / (name ++ ".members")) (String.intercalate "\n" observed)
  for item in faults do
    let dir := dir / "faults"
    IO.FS.writeBinFile (dir / (item.name ++ ".star")) item.source.toUTF8
    IO.FS.writeFile (dir / (item.name ++ ".events"))
      ("[" ++ String.intercalate ", " (item.effects.map toString) ++ "]")
    match item.go with
    | .error message => IO.FS.writeFile (dir / (item.name ++ ".diag")) message
    | .ok values => IO.FS.writeFile (dir / (item.name ++ ".members")) (String.intercalate "\n" values)
