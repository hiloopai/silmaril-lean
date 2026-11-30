module

public meta import CompilesToExamples.CompactLayoutScalar.Fixture
public meta import Silmaril.Compiler.C.Compact.Scalar.Codec

public meta section

open CompilesToExamples.CompactLayoutScalar
open Silmaril.Cerberus Silmaril.Compiler.C.Compact
open Silmaril.Project.CompilesTo Silmaril.Project.Shapes.C

private def expect {α ε : Type} [Repr ε] (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error reason => throw (IO.userError s!"{label}: {repr reason}")

private def jointStop : LayoutScalar.Stop → String
  | .inl failure => s!"Layout stopped: {repr failure}"
  | .inr failure => "Scalar stopped: " ++ describeStop failure

private def row (fixture : Fixture) (ail : Ail.TypedProgram) (core : Codec.FileBindings)
    (n : Int) : IO String := do
  let view := fixture.view
  let initial := entry view.ref.tag view.ref.object n
  let compact ← expect "compact member then cast" ((LayoutScalar.run view .int fixture.continuation initial).mapError jointStop)
  let projected ← expect "projected scalar Flow" ((LayoutScalar.runProjected view .int fixture.continuation (projected n)).mapError jointStop)
  let (loadedC2, c2) ← expect "C2" (fixture.runC2 ail n)
  let (loadedCore, core, actions) ← expect "Core" (fixture.runCore core n)
  let expected := n % 256
  unless compact.1 == ⟨.int, expected⟩ && projected.1 == compact.1 &&
      projected.2.field.observed == some n && projected.2.locals == LayoutScalar.scalarEntry n &&
      loadedC2 == n && loadedCore == n && c2 == expected && core == expected do
    throw (IO.userError s!"unexpected field or result at input {n}")
  return s!"{n}\t{loadedC2}\t{loadedCore}\t{compact.1.integer}\t{projected.1.integer}\t{c2}\t{core}\t{actions}\n"

public def main (args : List String) : IO Unit := do
  let [sourcePath, outputPath] := args | throw (IO.userError "expected source and output paths")
  let source ← IO.FS.readFile sourcePath
  let ail ← expect "frontend" (FrontendAil source)
  let fixture ← expect "typed field and cast projection" (project ail)
  let core ← expect "Explorer LP64 elaboration" (ElabAil ail)
  let rows ← ([37, -1, 300] : List Int).mapM (row fixture ail core)
  let out : System.FilePath := outputPath
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "field-cast.ail.sexp") (Probe.ailText ail ++ "\n")
  IO.FS.writeFile (out / "field-cast.core.sexp") (Probe.document core)
  IO.FS.writeFile (out / "field-cast.origins.sexp") fixture.origins
  IO.FS.writeFile (out / "field-cast.layout.sexp") (Layout.Expr.member fixture.view.ref .value).encode
  IO.FS.writeFile (out / "field-cast.scalar.sexp") (fixture.continuation.encode [.int])
  IO.FS.writeFile (out / "results.tsv")
    ("seed\tc2_load_i32\tcore_load_i32\tcompact\tprojected_flow\tc2\tcore\tcore_actions\n" ++
      String.join rows)
