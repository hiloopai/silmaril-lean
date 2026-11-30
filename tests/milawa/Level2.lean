module

import Silmaril.Logic.Milawa.Level2.Thms
import Silmaril.ProofFormats.Milawa.Level2.Defs
import Silmaril.Logic.Milawa.Level2.Dag.Thms
import Silmaril.Logic.Milawa.Level2.Recipe.Thms
import Silmaril.ProofFormats.Milawa.Level2.Dag.Defs
meta import Silmaril.ProofFormats.Milawa.Level2.Defs
meta import Silmaril.ProofFormats.Milawa.Level2.Dag.Defs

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

mutual
  private def testGraph (nodes : Array Level2.DagNode) : Appeal → Nat × Array Level2.DagNode
    | .node method conclusion children extras =>
      let (inputs, next) := testGraphs nodes children
      (next.size, next.push ⟨method, conclusion, inputs, extras⟩)

  private def testGraphs (nodes : Array Level2.DagNode) :
      List Appeal → List Nat × Array Level2.DagNode
    | [] => ([], nodes)
    | a :: as =>
      let (index, next) := testGraph nodes a
      let (indices, after) := testGraphs next as
      (index :: indices, after)
end

private def checkFixture (raw : Object) : Except String Bool := do
  let [rawName, rawHead, rawTree, rawArity, rawThms, rawAppeal] ← list raw
    | throw "expected differential fixture"
  let name ← symbol rawName
  let expectedHead ← truth rawHead
  let expectedTree ← truth rawTree
  let arities ← Wire.decodeArities rawArity
  let theorems ← (← list rawThms).mapM Wire.decodeFormula
  let ctx : Context := { arities, axioms := [], theorems, baseEval := true }
  let (head, tree, certified, graph) := match Wire.decodeLevel2Appeal rawAppeal with
    | .error _ => (false, false, false, false)
    | .ok (appeal@(.node method result premises extras)) =>
      let (root, nodes) := testGraph #[] appeal
      let dag : Level2.Dag := ⟨nodes, [root]⟩
      (Level2.checkRule ctx method result (premises.map Appeal.conclusion) extras,
        Level2.check ctx appeal, Level2.checked ctx appeal, dag.check ctx == some [result])
  if (head, tree, certified, graph) != (expectedHead, expectedTree, expectedTree, expectedTree) then
    throw s!"{name}: unexpected verdicts {(head, tree, certified, graph)}"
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
  IO.println s!"{data.1} branches, {data.2.1} differential cases, {data.2.2} checked tree and graph witnesses"

private def graphControls : Except String Bool := do
  let leaf := "(PNOT* (PEQUAL* (F X) Y))"
  let claim := "(PNOT* (POR* (PEQUAL* (F X) Y) (PEQUAL* (F X) Y)))"
  let source := s!"(BUILD.MERGE-NEGATIVES {claim} (#1=(THEOREM {leaf}) #1#))"
  let (raw, dag) ← Wire.readLevel2Dag source false
  let appeal ← Wire.decodeLevel2Appeal (← Wire.readObject source)
  let input ← Wire.decodeFormula (← Wire.readObject leaf)
  let ctx : Context := { prefixContext with
    arities := ("F", 1) :: prefixContext.arities, theorems := [input] }
  let some root := dag.nodes[1]? | throw "missing graph root"
  let forwardNodes := dag.nodes.set! 1 { root with premises := [0, 1] }
  let incorrectNodes := dag.nodes.set! 1 { root with conclusion := input }
  let forward := { dag with nodes := forwardNodes }
  let incorrect := { dag with nodes := incorrectNodes }
  let invalidRecipe : Level2.Recipe := .step .schema (.var 0) []
  return raw == (← Wire.readObject source) &&
    dag.nodes.size == 2 && root.premises == [0, 0] &&
    Level2.checked ctx appeal && dag.check ctx == some [appeal.conclusion] &&
    (dag.check { ctx with theorems := [] }).isNone &&
    (dag.check { ctx with arities := prefixContext.arities }).isNone &&
    dag.check { ctx with arities := ("F", 1) :: ("F", 2) :: prefixContext.arities } == some [appeal.conclusion] &&
    (dag.check { ctx with arities := ("F", 2) :: ("F", 1) :: prefixContext.arities }).isNone &&
    (forward.check ctx).isNone && (incorrect.check ctx).isNone &&
    (invalidRecipe.checkConclusion ctx (fun name n => ctx.arities.lookup name == some n) [(0, input)] []).isNone &&
    (({ dag with roots := [2] } : Level2.Dag).check ctx).isNone &&
    (Wire.readLevel2Dag "#1#" false).isOk == false &&
    (Wire.readLevel2Dag "#1=(#1#)" false).isOk == false &&
    (Wire.readLevel2Dag "(#1=(THEOREM (PEQUAL* X Y)) #1=NIL)" true).isOk == false

#guard graphControls == .ok true

#guard Level2.rules.all (fun rule => (rule.certify).isSome)

private def recipeControls : Bool :=
  match Level2.rules.head? with
  | none => false
  | some rule =>
    let changed : Level2.Rule := { rule with recipe := .input 1 }
    let outside := Level2.Pattern.var 99
    let result := Level2.Pattern.disj (.neg outside) outside
    let unscoped : Level2.Rule := { rule with
      result, recipe := .step .schema result [] }
    changed.certify.isNone && unscoped.certify.isNone

#guard recipeControls

private def factControls : Bool :=
  let term (n : Nat) := Term.quote (.cons (.nat n) .nil)
  let p := Formula.pequal (term 1) (term 1)
  let q := Formula.pequal (term 2) (term 2)
  let key : Level2.FactKey := ⟨.theorem, p⟩
  let collision : Level2.FactKey := ⟨.theorem, q⟩
  let ctx : Context := { prefixContext with theorems := [p] }
  let leaf : Level2.DagNode := ⟨.theorem, p, [], none⟩
  let graph (node : Level2.DagNode) : Level2.Dag := ⟨#[leaf, node], [0, 1]⟩
  hash key == hash collision &&
    (graph leaf).check ctx == some [p, p] &&
    ((graph leaf).check { ctx with theorems := [] }).isNone &&
    ((graph { leaf with conclusion := q }).check ctx).isNone &&
    ((graph { leaf with method := .axiom }).check ctx).isNone &&
    ((graph { leaf with premises := [1] }).check ctx).isNone &&
    ((graph { leaf with extras := some [] }).check ctx).isNone

#guard factControls

#print axioms Level2.witness_spec
#print axioms Level2.checked_derivable
#print axioms Level2.witness_of_baseline
#print axioms Level2.Dag.derivable
#print axioms Wire.level2Syntax
#print axioms Level2.certified_recipe
