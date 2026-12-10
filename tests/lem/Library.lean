module

public import Lean.Data.Json
public import Silmaril.Logic.Lem.Elaboration.Adapter.Tests
meta import Silmaril.Logic.Lem.Elaboration.Adapter.Tests
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! Evaluate pinned library declarations with the common linker and test policy. -/

open Silmaril.Logic.Lem Elaboration

public def main (args : List String) : IO Unit := do
  let [samples] := args | throw (IO.userError "expected a samples file")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile samples))
  let cases : List Sources ← IO.ofExcept (Lean.fromJson? json)
  for ss in cases do
    match AdapterTests.evaluate ss with
    | .ok values => IO.println (Lean.toJson values).compress
    | .error e => throw (IO.userError s!"{e.span.start.file} line {e.span.start.line} {e.message}")
