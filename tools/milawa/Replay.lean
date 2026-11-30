module

import Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.ProofFormats.Milawa.Defs

open Silmaril.Milawa

private def quotedData (source marker : String) : Except String Object := do
  let [_, suffix] := source.splitOn marker | throw "missing or ambiguous initial-context source marker"
  Wire.readLeadingObject suffix

/-- Compare the Lean context to the two literal arity lists and the first three axioms
in the pinned simplified checker source. No Lisp definitions are evaluated. -/
private def checkReferenceContext (source : String) : Except String Unit := do
  let base ← Wire.decodeArities (← quotedData source "(logic.initial-arity-table\n        ()\n        '")
  let ordinal ← Wire.decodeArities (← quotedData source "(core.initial-atbl ()\n                          (app '")
  if ordinal ++ base != prefixContext.arities then
    throw "initial arities differ from the pinned Milawa source"
  let data ← quotedData source "(core.initial-axioms\n        ()\n        (app '"
  let .cons reflexivity (.cons equality (.cons tNotNil _)) := data
    | throw "expected the first three initial axioms"
  let axioms ← [reflexivity, equality, tNotNil].mapM Wire.decodeFormula
  if axioms ≠ prefixContext.axioms then
    throw "initial axioms differ from the pinned Milawa source"

private def profile : Staged.Profile where
  codec := Wire.stagedSyntax
  arities := prefixContext.arities.toObject
  axioms := prefixContext.axioms.map Formula.toObject

private def replay (text : String) : Except String (List String) := do
  let [first@(.verify name1 ..), second@(.verify name2 ..)] ← Wire.readStagedPrefix 2 text
    | throw "expected two VERIFY events"
  if name1 != "THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL" || name2 != "THEOREM-NOT-T-OR-NOT-NIL" then
    throw "unexpected source event names or order"
  let some next := Staged.State.initial.step profile first | throw s!"rejected {name1}"
  let some _ := next.step profile second | throw s!"rejected {name2}"
  return [name1, name2]

public def main (args : List String) : IO UInt32 := do
  let [source, events] := args | throw (IO.userError "usage: Replay.lean <verified source> <verified events>")
  IO.ofExcept (checkReferenceContext (← IO.FS.readFile source))
  let names ← IO.ofExcept (replay (← IO.FS.readFile events))
  for name in names do
    IO.println s!"accepted {name}"
  return 0
