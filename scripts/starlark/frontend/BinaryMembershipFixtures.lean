module

public import Silmaril.Languages.Starlark.Frontend.Module.BinaryMembershipChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.BinaryMembershipChecks

public section

open Silmaril.Languages.Starlark.Frontend.Module.BinaryMembershipChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: BinaryMembershipFixtures <directory>")
  let path : System.FilePath := dir
  IO.FS.createDirAll path
  for fixture in fixtures do
    IO.FS.writeBinFile (path / (fixture.name ++ ".star")) fixture.source.toUTF8
    IO.FS.writeFile (path / (fixture.name ++ ".want")) (String.intercalate "\n"
      [fixture.category, fixture.goError, fixture.result.getD "<nil>", fixture.events.getD "<nil>"])
