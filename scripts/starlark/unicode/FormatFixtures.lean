module

import Silmaril.Languages.Starlark.Frontend.Module.StringFormatChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringFormatChecks

open Silmaril.Languages.Starlark.Frontend.Module

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "expected a fixture output directory")
  let dir : System.FilePath := output
  for (name, source) in stringFormatFixtures do
    IO.FS.writeFile (dir / (name ++ ".star")) source
