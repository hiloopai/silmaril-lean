module

import Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.ProofFormats.Milawa.Defs

open Silmaril.Milawa

private def quotedData (source marker : String) : Except String Object := do
  let [_, suffix] := source.splitOn marker | throw "missing or ambiguous initial-context source marker"
  Wire.readLeadingObject suffix

private def decodeArities : Object → Except String ArityTable
  | .symbol "NIL" => pure []
  | .cons (.cons (.symbol name) (.nat arity)) tail =>
    return (name, arity) :: (← decodeArities tail)
  | _ => throw "invalid initial arity table"

/-- Compare the Lean context to the two literal arity lists and the first three axioms
in the pinned simplified checker source. No Lisp definitions are evaluated. -/
private def checkReferenceContext (source : String) : Except String Unit := do
  let base ← decodeArities (← quotedData source "(logic.initial-arity-table\n        ()\n        '")
  let ordinal ← decodeArities (← quotedData source "(core.initial-atbl ()\n                          (app '")
  if ordinal ++ base != prefixContext.arities then
    throw "initial arities differ from the pinned Milawa source"
  let data ← quotedData source "(core.initial-axioms\n        ()\n        (app '"
  let .cons reflexivity (.cons equality (.cons tNotNil _)) := data
    | throw "expected the first three initial axioms"
  let axioms ← [reflexivity, equality, tNotNil].mapM Wire.decodeFormula
  if axioms ≠ prefixContext.axioms then
    throw "initial axioms differ from the pinned Milawa source"

private def replay (text : String) : Except String (List String) := do
  let [first, second] ← Wire.readPrefix 2 text | throw "expected two VERIFY events"
  if first.name != "THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL" || second.name != "THEOREM-NOT-T-OR-NOT-NIL" then
    throw "unexpected source event names or order"
  let some next := first.apply prefixContext | throw s!"rejected {first.name}"
  let some _ := second.apply next | throw s!"rejected {second.name}"
  return [first.name, second.name]

public def main (args : List String) : IO UInt32 := do
  let [source, events] := args | throw (IO.userError "usage: Replay.lean <verified source> <verified events>")
  IO.ofExcept (checkReferenceContext (← IO.FS.readFile source))
  let names ← IO.ofExcept (replay (← IO.FS.readFile events))
  for name in names do
    IO.println s!"accepted {name}"
  return 0
