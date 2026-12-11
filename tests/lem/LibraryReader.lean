module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Goals
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Goals
import tests.lem.library.words.Logical
meta import tests.lem.library.words.Logical
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical

/-! # Read each ordinary job and selected claim in the two original word libraries and their imports -/

open Silmaril.Logic.Lem Elaboration Reconstruction.Expression.Read.Combined

private def readLibrary (t : Surface.Target) (ss : Sources) : IO Unit := do
  let profile := { Tests.Standard.mathematical t with words? := some Tests.Words.release }
  match Standard.linkSources t ss (profile := profile) with
  | .error err => throw <| IO.userError (reprStr err)
  | .ok d =>
    let mut signed := 0
    let mut inferred := 0
    for job in d.development.files.jobs.attach do
      match job with
      | ⟨.definition k _ spec _, mem⟩ =>
        unless (job? d mem 96).isSome do
          throw <| IO.userError s!"{repr t} declined definition {repr k}"
        if spec.isSome then signed := signed + 1 else inferred := inferred + 1
      | _ => pure ()
    let qs := d.development.obligations
    for q in qs do
      unless (goal? d q 96).isSome do
        throw <| IO.userError s!"{repr t} declined claim {repr q.key}"
    let count (root : String) := qs.countP (fun q => q.key.head? == some root)
    let actual := (signed, inferred, qs.length, count "Word", count "Machine_word")
    let expected := if t == .hol then (135, 11, 903, 216, 50) else (132, 11, 904, 216, 51)
    unless actual == expected do
      throw <| IO.userError s!"{repr t} unexpected inventory {repr actual}"
    IO.println s!"{repr t} read {signed} signed and {inferred} inferred jobs, {qs.length} claims"

public def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "expected the pinned Lem library path"
  let names := ["bool", "basic_classes", "function", "maybe", "num", "tuple", "list", "string", "show",
    "word", "machine_word"]
  let ss ← names.mapM fun n => do
    let name := n ++ ".lem"
    return (name, ← IO.FS.readFile (System.FilePath.mk root / name))
  readLibrary .hol ss
  readLibrary .isabelle ss
