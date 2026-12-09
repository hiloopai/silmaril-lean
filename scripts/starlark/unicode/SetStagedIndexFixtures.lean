import Silmaril.Languages.Starlark.Frontend.Module.SetStagedIndexChecks

open Silmaril.Languages.Starlark.Frontend.Module.SetStagedIndexChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: SetStagedIndexFixtures <directory>")
  let directory : System.FilePath := dir
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "rhs-cutoff.wide") cutoff.source
  for fixture in fixtures do
    let stem := fixture.family ++ "_" ++ fixture.label
    IO.FS.writeFile (directory / (stem ++ ".star")) fixture.source
    let tag := if fixture.fault.isSome then "fault" else "success"
    let rows := observed.zip fixture.expected
    let output := (tag :: fixture.fault.getD "" :: rows.map (fun (key, value) => key ++ "\t" ++ value))
    IO.FS.writeFile (directory / (stem ++ ".want")) (String.intercalate "\n" output)
