import Silmaril.Languages.Starlark.Frontend.Module.SetDictIndexChecks

open Silmaril.Languages.Starlark.Frontend.Module.SetDictIndexChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: SetDictIndexFixtures <directory>")
  let directory : System.FilePath := dir
  IO.FS.createDirAll directory
  for fixture in fixtures do
    let stem := fixture.family ++ "_" ++ fixture.label
    IO.FS.writeFile (directory / (stem ++ ".star")) fixture.source
    let tag := if fixture.wider.isSome then "wider" else if fixture.fault.isSome then "fault" else "success"
    let rows := observed.zip (fixture.wider.getD fixture.expected)
    let output := (tag :: fixture.fault.getD "" :: rows.map (fun (key, value) => key ++ "\t" ++ value))
    IO.FS.writeFile (directory / (stem ++ ".want")) (String.intercalate "\n" output)
