module

import Silmaril.Logic.Milawa.Level2.Thms
import Silmaril.ProofFormats.Milawa.Level2.Defs
meta import Silmaril.ProofFormats.Milawa.Level2.Defs

open Silmaril.Milawa

private def symbol : Object → Except String String
  | .symbol name => pure name
  | _ => throw "expected symbol"

private def truth : Object → Except String Bool
  | .symbol "T" => pure true
  | .symbol "NIL" => pure false
  | _ => throw "expected T or NIL"

private def list (raw : Object) : Except String (List Object) := do
  let some values := raw.properList | throw "expected proper list"
  return values

private def checkFixture (raw : Object) : Except String Bool := do
  let [rawName, rawHead, rawTree, rawArity, rawThms, rawAppeal] ← list raw
    | throw "expected differential fixture"
  let name ← symbol rawName
  let expectedHead ← truth rawHead
  let expectedTree ← truth rawTree
  let arities ← Wire.decodeArities rawArity
  let theorems ← (← list rawThms).mapM Wire.decodeFormula
  let ctx : Context := { arities, axioms := [], theorems, baseEval := true }
  let (head, tree, certified) := match Wire.decodeLevel2Appeal rawAppeal with
    | .error _ => (false, false, false)
    | .ok (appeal@(.node method result premises extras)) =>
      (Level2.checkRule ctx method result (premises.map Appeal.conclusion) extras,
        Level2.check ctx appeal, Level2.checked ctx appeal)
  if (head, tree, certified) != (expectedHead, expectedTree, expectedTree) then
    throw s!"{name}: expected {(expectedHead, expectedTree, expectedTree)}, got {(head, tree, certified)}"
  return certified

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: Level2.lean <source differential cases>")
  let text ← IO.FS.readFile path
  let data ← IO.ofExcept do
    let [sourceNames, cases] ← list (← Wire.readObject text)
      | throw "expected dispatcher names and differential cases"
    let names ← (← list sourceNames).mapM symbol
    if names != Level2.rules.map Level2.Rule.name then
      throw "Level 2 names or dispatcher order differ from the pinned source"
    let verdicts ← (← list cases).mapM checkFixture
    return (names.length, verdicts.length, (verdicts.filter id).length)
  IO.println s!"{data.1} branches, {data.2.1} differential cases, {data.2.2} checked Level 1 witnesses"

#print axioms Level2.witness_spec
#print axioms Level2.checked_derivable
#print axioms Level2.witness_of_baseline
#print axioms Wire.level2Syntax
