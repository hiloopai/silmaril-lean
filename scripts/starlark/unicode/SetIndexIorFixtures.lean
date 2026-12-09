import Silmaril.Languages.Starlark.Frontend.Module.SetIndexIorChecks

open Silmaril.Languages.Starlark.Frontend.Module.SetIndexIorChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: SetIndexIorFixtures <directory>")
  let directory : System.FilePath := dir
  IO.FS.createDirAll directory
  for fixture in fixtures do
    IO.FS.writeFile (directory / (fixture.label ++ ".star")) fixture.source
    let tag := if fixture.wider.isSome then "wider" else if fixture.fault.isSome then "fault" else "success"
    let rows := observed.zip (fixture.wider.getD fixture.expected)
    let output := (tag :: fixture.fault.getD "" :: rows.map (fun (key, value) => key ++ "\t" ++ value))
    IO.FS.writeFile (directory / (fixture.label ++ ".want")) (String.intercalate "\n" output)
