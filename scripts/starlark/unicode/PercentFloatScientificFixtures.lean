module

import Silmaril.Languages.Starlark.Frontend.Module.PercentFloatScientificChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.PercentFloatScientificChecks

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Frontend.Module

private def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, source, values) in percentFloatScientificSuccess do
    IO.FS.writeFile (dir / (name ++ ".star")) source
    for (global, bytes) in values do
      IO.FS.writeBinFile (dir / (name ++ "." ++ global ++ ".bytes")) bytes
  for (name, source, _) in percentFloatScientificFailures do
    IO.FS.writeFile (dir / (name ++ ".star")) source

private def verify (dir : System.FilePath) : IO Unit := do
  let input ← IO.FS.Handle.mk (dir / "go-bits.txt") .read
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [bits, lower, upper] := (line.trimAscii.toString.splitOn " ") |
      throw (IO.userError s!"invalid oracle row: {line}")
    let some word := bits.toNat? | throw (IO.userError s!"invalid binary64 word: {bits}")
    for (format, expected) in [("%e", lower), ("%E", upper)] do
      let result := percentQuery (default : Heap) format.toUTF8.data (.scalar (.float word.toUInt64))
      unless result.toOption == some (.string expected) do
        throw (IO.userError s!"bits={bits} {format}, expected {expected}, got {repr result}")
    count := count + 1
  if count < 32768 then throw (IO.userError s!"incomplete oracle: {count} words")
  IO.println s!"Lean percentQuery matched both fields on {count} encodings"

public def main (args : List String) : IO Unit :=
  match args with
  | ["emit", dir] => emit dir
  | ["verify", dir] => verify dir
  | _ => throw (IO.userError "expected (emit|verify) and a fixture directory")
