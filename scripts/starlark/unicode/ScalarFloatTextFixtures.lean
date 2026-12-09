module

import Silmaril.Languages.Starlark.Frontend.Module.ScalarFloatTextChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.ScalarFloatTextChecks

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Frontend.Module

private def eval (source : String) : IO Silmaril.Languages.Starlark.Modules.Published :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok published _) => pure published
  | .ok (.error error _) => throw (IO.userError s!"runtime error: {repr error}")
  | .error _ => throw (IO.userError "frontend rejected fixture")

private def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "body.star") scalarFloatTextBody
  IO.FS.writeFile (dir / "globals.txt") (String.intercalate "\n" scalarFloatTextGlobals ++ "\n")
  IO.FS.writeFile (dir / "success.star") scalarFloatTextSuccess
  let published ← eval scalarFloatTextSuccess
  let values ← IO.FS.Handle.mk (dir / "values.txt") .write
  for name in scalarFloatTextSuccessGlobals do
    let some bytes := (published.exports.lookup name).bind Value.stringBytes? |
      throw (IO.userError s!"no string export {name}")
    values.putStrLn name
    IO.FS.writeBinFile (dir / (name ++ ".bytes")) ⟨bytes⟩
  let faults ← IO.FS.Handle.mk (dir / "faults.txt") .write
  for (name, source, _, message) in scalarFloatTextFailures do
    IO.FS.writeFile (dir / (name ++ ".star")) source
    faults.putStrLn s!"{name}\t{message.getD "oversize"}"

private def verify (dir : System.FilePath) : IO Unit := do
  let input ← IO.FS.Handle.mk (dir / "words.tsv") .read
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let word :: expression :: expected := line.trimAscii.toString.splitOn "\t" |
      throw (IO.userError s!"invalid oracle row: {line}")
    let published ← eval ("x = " ++ expression ++ "\n" ++ scalarFloatTextBody)
    let some (.scalar (.float bits)) := published.exports.lookup "x" |
      throw (IO.userError s!"{expression} did not produce a float")
    if word == "nan" then
      unless 0x7ff0000000000000 < Silmaril.Languages.Starlark.Binary64.abs bits do
        throw (IO.userError s!"{expression} did not produce a NaN")
    else unless word.toNat? == some bits.toNat do
      throw (IO.userError s!"{expression} expected word {word}, got {bits}")
    unless expected.length == scalarFloatTextGlobals.length do
      throw (IO.userError s!"wrong number of outputs on row for {expression}")
    for (name, text) in scalarFloatTextGlobals.zip expected do
      let actual := published.exports.lookup name
      unless (actual.bind Value.stringBytes?) == some text.toUTF8.data do
        throw (IO.userError s!"{expression}: {name} expected {text}, got {repr actual}")
    count := count + 1
  unless count == 310 do throw (IO.userError s!"expected 310 source-level oracle rows, got {count}")
  IO.println s!"Lean matched pinned Go for all seven public source outputs on {count} encodings/cases"

public def main (args : List String) : IO Unit :=
  match args with
  | ["emit", dir] => emit dir
  | ["verify", dir] => verify dir
  | _ => throw (IO.userError "expected (emit|verify) and a fixture directory")
