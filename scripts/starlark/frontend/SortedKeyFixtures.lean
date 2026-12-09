module

public import Silmaril.Languages.Starlark.Frontend.Module.SortedKeyChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.SortedKeyChecks

public section

open Silmaril.Languages.Starlark.Frontend.Module.SortedKeyChecks

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "usage: SortedKeyFixtures <directory>")
  let path : System.FilePath := directory
  IO.FS.createDirAll path
  for fixture in fixtures do
    IO.FS.writeBinFile (path / (fixture.name ++ ".star")) fixture.source.toUTF8
    IO.FS.writeFile (path / (fixture.name ++ ".want")) (String.intercalate "\n"
      [fixture.category, fixture.goError, fixture.result.getD "<nil>", fixture.events.getD "<nil>"])
