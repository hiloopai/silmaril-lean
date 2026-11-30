module

import Silmaril.Logic.Milawa.InitialTheory.Defs
import Silmaril.ProofFormats.Milawa.Admission.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs
meta import Silmaril.ProofFormats.Milawa.Admission.Defs

public section

open Silmaril.Milawa

/-- The opt-in wrapper supplies the original source bytes after verification. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the verified milawa2.lsp path")
  let decoded := (← IO.ofExcept (Wire.initialState (← IO.FS.readFile path))).context
  let expected := InitialTheory.context
  if decoded.arities ≠ expected.arities then throw (IO.userError "initial arity table differs")
  if decoded.theorems ≠ expected.theorems || decoded.baseEval != expected.baseEval ||
      decoded.induction != expected.induction then
    throw (IO.userError "initial theorem table or rule flags differ")
  let clauses := InitialTheory.literalClauses ++ InitialTheory.equationClauses
  if decoded.axioms.length != clauses.length then throw (IO.userError "initial clause count differs")
  for (((name, clause), original), index) in (clauses.zip decoded.axioms).zipIdx do
    if clause ≠ original then throw (IO.userError s!"initial clause {index + 1} ({name}) differs")
  IO.println (s!"matched {decoded.arities.length} ordered arities and " ++
    s!"{InitialTheory.literalClauses.length} literal clauses + " ++
    s!"{InitialTheory.equationClauses.length} translated equations in order, " ++
    "with empty theorems and base-eval/induction enabled")
