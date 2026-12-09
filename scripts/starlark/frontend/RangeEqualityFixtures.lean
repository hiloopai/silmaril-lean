module

public import Silmaril.Languages.Starlark.Frontend.Module.RangeEqualityChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.RangeEqualityChecks

public section

open Silmaril.Languages.Starlark.Frontend.Module.RangeEqualityChecks

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "usage: RangeEqualityFixtures <directory>")
  let path : System.FilePath := directory
  IO.FS.createDirAll path
  for fixture in fixtures do
    IO.FS.writeFile (path / (fixture.name ++ ".star")) fixture.source
    IO.FS.writeFile (path / (fixture.name ++ ".want")) (String.intercalate "\n"
      [match fixture.kind with
        | .shared => "shared"
        | .widerGo => "wider-go"
        | .checkedDomain => "checked-domain",
        fixture.goFault.getD "", fixture.goOut.getD "<nil>", fixture.events.getD "<nil>"])
