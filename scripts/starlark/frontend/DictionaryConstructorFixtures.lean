module

public import Silmaril.Languages.Starlark.Frontend.Module.DictionaryConstructorChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.DictionaryConstructorChecks

public section

open Silmaril.Languages.Starlark.Frontend.Module.DictionaryConstructorChecks

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "usage: DictionaryConstructorFixtures <directory>")
  let path : System.FilePath := directory
  IO.FS.createDirAll path
  for fixture in fixtures do
    IO.FS.writeBinFile (path / (fixture.name ++ ".star")) fixture.source.toUTF8
    IO.FS.writeFile (path / (fixture.name ++ ".want")) (String.intercalate "\n"
      [fixture.category, fixture.goError, fixture.result.getD "<nil>", fixture.events.getD "<nil>"])
