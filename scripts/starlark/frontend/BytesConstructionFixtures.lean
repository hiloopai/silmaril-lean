module

public import Silmaril.Languages.Starlark.Frontend.Module.BytesConstructionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.BytesConstructionChecks

public section

open Silmaril.Languages.Starlark.Frontend.Module.BytesConstructionChecks

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "usage: BytesConstructionFixtures <directory>")
  let path : System.FilePath := directory
  IO.FS.createDirAll path
  for control in controls do
    let fixture := control.oracle
    IO.FS.writeBinFile (path / (fixture.name ++ ".star")) fixture.source.toUTF8
    IO.FS.writeFile (path / (fixture.name ++ ".want")) (String.intercalate "\n"
      [fixture.category, fixture.goError, fixture.result.getD "<nil>", fixture.events.getD "<nil>"])
