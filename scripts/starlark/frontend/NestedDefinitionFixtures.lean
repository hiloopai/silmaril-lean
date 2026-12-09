module

public import Silmaril.Languages.Starlark.Frontend.Module.NestedDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.NestedDefinitionChecks

public section

open Silmaril.Languages.Starlark.Frontend.Module.NestedDefinitionChecks

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "usage: NestedDefinitionFixtures <directory>")
  let path : System.FilePath := directory
  IO.FS.createDirAll path
  for fixture in fixtures do
    IO.FS.writeFile (path / (fixture.name ++ ".star")) fixture.source
    IO.FS.writeFile (path / (fixture.name ++ ".want")) (String.intercalate "\n"
      [if fixture.unsupported.isSome then "wider" else "shared",
        fixture.fault.getD "", fixture.result.getD "<nil>", fixture.events.getD "<nil>"])
