module

public import Lean.Data.Json
public import Silmaril.Logic.Lem.Elaboration.Adapter.Tests
meta import Silmaril.Logic.Lem.Elaboration.Adapter.Tests
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! Query the real library with the stock linker, then run selected source
declarations through the common linker with the small test policy. -/

open Silmaril.Logic.Lem Elaboration

private def closure (fs : List Surface.File) (f : Surface.File) : List Surface.File :=
  let step (names : List String) :=
    (names ++ fs.flatMap fun x =>
      if (moduleName x).any names.contains then dependencies x else []).eraseDups
  let names := (List.range fs.length).foldl (fun ns _ => step ns) (moduleName f).toList
  fs.filter fun x => (moduleName x).any names.contains

private def library (paths : List String) : IO Unit := do
  let fs ← paths.mapM fun (path : String) => do
    let text ← IO.FS.readFile path
    match Surface.parseFileNamed ((System.FilePath.mk path).fileName.getD path) text with
    | .error e => throw (IO.userError e.message)
    | .ok f => return f
  for f in fs do
    let inputs := closure fs f
    let blocked := match linkFiles .hol inputs with
      | .ok _ => none
      | .error d => some (d.span.start.file, d.span.start.line, d.message)
    IO.println (Lean.toJson (f.filename, inputs.length, blocked)).compress

public def main (args : List String) : IO Unit := do
  let samples :: paths := args | throw (IO.userError "expected sources and library paths")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile samples))
  let cases : List Sources ← IO.ofExcept (Lean.fromJson? json)
  for ss in cases do
    match AdapterTests.evaluate ss with
    | .ok values => IO.println (Lean.toJson values).compress
    | .error e => throw (IO.userError s!"{e.span.start.file} line {e.span.start.line} {e.message}")
  library paths
