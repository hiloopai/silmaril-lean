module

import Silmaril.Logic.Milawa.Level11.Elim.Thms
meta import Silmaril.Logic.Milawa.Level11.Elim.Thms

namespace Silmaril.Milawa.Level11.Elim.Tests

open Level1 (Appeal)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def carX : Term := unary "CAR" x
private def cdrY : Term := unary "CDR" y
private def backupZ : Term := unary "NOT" (unary "CONSP" z)
private def kept : Term := .quote (.nat 2)
private def appliedLambda (actual : Term) : Term :=
  .lambda ["A"] (unary "CAR" (.var "A")) (.cons actual .nil)

private def names : Names :=
  [("X", ["A", "X", "B", "A"]), ("Y", ["P"]), ("Y", ["Q", "R"]),
    ("UNPREFERRED", ["Y", "D", "E"])]

-- Occurrence counts, first ties, backup scan and lambda boundaries.
example : chooseVar [backupZ, cdrY, carX] = some "Y" := by decide
example : chooseVar [backupZ, cdrY, carX, unary "CDR" x] = some "X" := by decide
example : chooseVar [appliedLambda carX, backupZ, unary "NOT" (unary "CONSP" x)] =
    some "Z" := by decide
example : chooseVar [appliedLambda carX] = none := by decide

-- Difference removes the free X, deduplication keeps the last A, and a
-- binder named A does not prevent A from being selected.
private def firstOld : Clause := [carX, appliedLambda x]
private def secondOld : Clause := [cdrY]
example : select names firstOld = some ⟨"X", "B", "A"⟩ := by decide
example : select names secondOld = some ⟨"Y", "D", "E"⟩ := by decide
example : select [("X", ["A", "B"])] [carX, appliedLambda (.var "A")] =
    none := by decide
example : select [("X", ["A"]), ("Y", ["B", "C"])] firstOld = none := by decide

private def introducedX : Term := .call "CONS" (.cons (.var "B") (.cons (.var "A") .nil))
private def introducedY : Term := .call "CONS" (.cons (.var "D") (.cons (.var "E") .nil))
private def firstBlock : Goals :=
  [[unary "CONSP" x, carX, appliedLambda x], [unary "CAR" introducedX, appliedLambda introducedX]]
private def secondBlock : Goals := [[unary "CONSP" y, cdrY], [unary "CDR" introducedY]]
private def firstGoals : Goals := firstBlock ++ [[kept], [kept]]
private def allGoals : Goals := firstBlock ++ [[kept]] ++ secondBlock
private def beforeFirst : Goals := [firstOld, [kept], [kept]]
private def beforeAll : Goals := [firstOld, [kept], secondOld]

private def fixture (current : Goals) : Context where
  arities := [("CAR", 1), ("CDR", 1), ("CONSP", 1), ("CONS", 2), ("NOT", 1), ("EQUAL", 2)]
  axioms := sourceAxioms ++ (goalFormulas current).getD []
  theorems := sourceTheorems ++ [literal kept]

private def firstCtx := fixture firstGoals
private def allCtx := fixture allGoals

private theorem firstEnv : Environment firstCtx :=
  ⟨rfl, rfl, rfl, rfl, sourceObligations_iff.mp (by decide)⟩
private theorem allEnv : Environment allCtx :=
  ⟨rfl, rfl, rfl, rfl, sourceObligations_iff.mp (by decide)⟩

private def leaf (f : Formula) : Appeal := .node .axiom f [] .none
private def keep : Appeal := .node .theorem (literal kept) [] .none
private def firstChildren : List Appeal :=
  ((goalFormulas firstBlock).getD []).map leaf ++ [keep, leaf (literal kept)]
private def allChildren : List Appeal :=
  ((goalFormulas firstBlock).getD []).map leaf ++ [keep] ++
    ((goalFormulas secondBlock).getD []).map leaf

example : sourceStepOk firstCtx .first names beforeFirst firstGoals = true := by decide
example : sourceStepOk allCtx .all names beforeAll allGoals = true := by decide
example : sourceStepOk allCtx .all names beforeAll (secondBlock ++ [[kept]] ++ firstBlock) =
    false := by decide
example : sourceStepOk firstCtx .first names beforeFirst (firstBlock ++ [[kept]]) =
    false := by decide
example : sourceStepOk firstCtx .first [("X", ["NIL", "A"])] beforeFirst beforeFirst =
    false := by decide

-- The runner's progress test is distinct from the checker for recorded steps.
example : run .first [] [[kept]] = some [[kept]] := by decide
example : run .all [] [[kept]] = none := by decide
example : run .all names beforeAll = some allGoals := by decide
example : sourceStepOk allCtx .all [] [[kept]] [[kept]] = true := by decide
example : sourceStepOk allCtx .all [] [] [] = true := by decide
example : sourceStepOk allCtx .first [] [] [] = false := by decide

private def firstClaim := (clauseFormula firstOld).getD (literal kept)
example : firstClaim ∉ firstCtx.axioms ∧ firstClaim ∉ firstCtx.theorems := by decide
example : firstClaim ∉ allCtx.axioms ∧ literal cdrY ∉ allCtx.axioms := by decide

#guard match compileStepWith firstCtx firstEnv .first names beforeFirst firstGoals firstChildren with
  | some [root@(.node .contraction _ _ .none), .node .theorem tail₁ [] .none, .node .axiom tail₂ [] .none] =>
    root.claim == firstClaim && tail₁ == literal kept && tail₂ == literal kept && root.checkTree firstCtx
  | _ => false

#guard match compileStepWith allCtx allEnv .all names beforeAll allGoals allChildren with
  | some [first@(.node .contraction _ _ .none), .node .theorem middle [] .none,
      second@(.node .contraction _ _ .none)] =>
    first.claim == firstClaim && middle == literal kept && second.claim == literal cdrY &&
      first.checkTree allCtx && second.checkTree allCtx
  | _ => false

#guard match compileStepWith allCtx allEnv .all [] [[kept]] [[kept]] [keep] with
  | some [.node .theorem f [] .none] => f == literal kept
  | _ => false

#guard match compileStepWith firstCtx firstEnv .first [] [[kept]] [[kept]] [keep] with
  | some [.node .theorem f [] .none] => f == literal kept
  | _ => false

#guard (compileStepWith allCtx allEnv .all names [] [] []).any List.isEmpty
#guard (compileStepWith allCtx allEnv .all names beforeAll allGoals allChildren.reverse).isNone

private def badChild : Appeal := .node .theorem (((goalFormulas firstBlock).getD []).head?.getD firstClaim) [] .none
#guard (compileStepWith firstCtx firstEnv .first names beforeFirst firstGoals
  (badChild :: firstChildren.drop 1)).isNone

#print axioms chooseVar
#print axioms select
#print axioms run
#print axioms sourceStepOk
#print axioms source_layout
#print axioms selection_valid
#print axioms specialization_eq
#print axioms sourceObligations_iff
#print axioms compileStepWith
#print axioms compileStepWith_complete
#print axioms compileStepWith_checked
#print axioms compileStepWith_derives

end Silmaril.Milawa.Level11.Elim.Tests
