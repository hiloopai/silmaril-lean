import Silmaril.Languages.Starlark.Frontend.Module.FailChecks

open Silmaril.Languages.Starlark.Frontend.Module.FailChecks

private def hex (bytes : Array UInt8) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (bytes.toList.flatMap fun b => [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: FailFixtures <fixture-directory>")
  IO.FS.createDirAll dir
  for f in fixtures do
    IO.FS.writeBinFile (dir ++ "/" ++ f.name ++ ".star") f.source.toUTF8
    IO.FS.writeFile (dir ++ "/" ++ f.name ++ ".want")
      s!"{f.category}\n{hex f.goMessage}\n{f.events}\n"
