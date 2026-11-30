module

public meta import CompilesToExamples.CompactLayout.Fixture
public meta import CompilesToExamples.CompactLayout.Model

public meta section

open CompilesToExamples.CompactLayout
open Silmaril.Cerberus Silmaril.Cerberus.Ail Silmaril.Compiler.C.Compact.Layout
open Silmaril.Project.CompilesTo Silmaril.Project.Shapes.C

private def expect {α ε : Type} [Repr ε] (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error why => throw (IO.userError s!"{label}: {repr why}")

public def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected output directory")
  let output : System.FilePath := out
  IO.FS.createDirAll output
  let ail ← expect "member frontend" (FrontendAil cText)
  let projection ← expect "member projection" (projectMember ail)
  let core ← expect "member elaboration" (ElabAil ail)
  unless projection.entriesRelated core do throw (IO.userError "unrelated member entries")
  let compact := evalValue projection.expr projection.compact
  let c2 := projection.c2Result ail
  let coreResult := projection.coreResult core
  unless compact == .ok (.signed .sint 37) && c2 == some 37 && coreResult.map Prod.fst == some 37 do
    throw (IO.userError s!"unexpected member observations: {repr compact}, {repr c2}, {repr coreResult}")
  IO.println s!"member: compact {repr compact}, C2 {repr c2}, Core result/actions {repr coreResult}"
  IO.FS.writeFile (output / "member.ail.sexp") (Probe.ailText ail ++ "\n")
  IO.FS.writeFile (output / "member.core.sexp") (Probe.document core)
  IO.FS.writeFile (output / "member.sexp") projection.expr.encode
  IO.FS.writeFile (output / "member.origins.sexp") projection.originText
  for (name, expr) in [("sizeof", slabSize), ("offsetof", slabOffset),
      ("array-read", arrayRead), ("array-past", arrayPast)] do
    IO.FS.writeFile (output / (name ++ ".sexp")) expr.encode
  for (name, source, expected) in [("sizeof", sizeofC, some 12), ("offsetof", offsetofC, some 4),
      ("offset", offsetC, none)] do
    let ail ← expect (name ++ " frontend") (FrontendAil source)
    unless queryResult ail == expected do
      throw (IO.userError s!"unexpected {name} Ail structural observation: {repr (queryResult ail)}")
    IO.FS.writeFile (output / (name ++ ".ail.sexp")) (Probe.ailText ail ++ "\n")
    match ElabAil ail with
    | .ok _ => throw (IO.userError s!"expected ElabAil to decline {name}")
    | .error reason => IO.println s!"{name}: ElabAil declined with {repr reason}"
