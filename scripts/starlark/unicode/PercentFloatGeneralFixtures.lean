module

import Silmaril.Languages.Starlark.Frontend.Module.PercentFloatGeneralChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.PercentFloatGeneralChecks

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Frontend.Module

private def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let values ← IO.FS.Handle.mk (dir / "checked-values.txt") .write
  for (name, source, observations) in percentFloatGeneralSuccess do
    IO.FS.writeFile (dir / (name ++ ".star")) source
    for (global, bytes) in observations do
      values.putStrLn s!"{name} {global}"
      IO.FS.writeBinFile (dir / (name ++ "." ++ global ++ ".bytes")) bytes
  let faults ← IO.FS.Handle.mk (dir / "checked-faults.txt") .write
  for (name, source, _, message) in percentFloatGeneralFailures do
    IO.FS.writeFile (dir / (name ++ ".star")) source
    if let some text := message then faults.putStrLn s!"{name}\t{text}"

private def verify (dir : System.FilePath) : IO Unit := do
  let input ← IO.FS.Handle.mk (dir / "general-words.txt") .read
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [bits, lower, upper] := line.trimAscii.toString.splitOn " " |
      throw (IO.userError s!"invalid oracle row: {line}")
    let some word := bits.toNat? | throw (IO.userError s!"invalid binary64 word: {bits}")
    for (field, expected) in [("%g", lower), ("%G", upper)] do
      let result := percentQuery (default : Heap) field.toUTF8.data (.scalar (.float word.toUInt64))
      unless (result.toOption.bind Value.stringBytes?) == some expected.toUTF8.data do
        throw (IO.userError s!"bits={bits} {field}, expected {expected}, got {repr result}")
    count := count + 1
  unless count == 44746 do throw (IO.userError s!"expected 44746 words, got {count}")
  IO.println s!"Lean percentQuery matched both Go field byte strings on {count} encodings"

public def main (args : List String) : IO Unit :=
  match args with
  | ["emit", dir] => emit dir
  | ["verify", dir] => verify dir
  | _ => throw (IO.userError "expected (emit|verify) and a fixture directory")
