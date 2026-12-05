module

import Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Thms
meta import Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Thms

namespace Silmaril.Milawa.Level11.ConditionalEqsubst.Tests

private def x : Term := .var "X"
private def h : Term := .var "H"
private def f (a : Term) : Term := unary "F" a
private def lhs := f x
-- The installed RHS contains LHS. Replacement never rewrites the inserted RHS.
private def rhs := f lhs
private def extras : Extras := ⟨h, lhs, rhs⟩
private def kept : Term := .call "KEEP" .nil
private def appliedLambda (arg : Term) : Term :=
  .lambda ["V"] (f (.var "V")) (.cons arg .nil)

private def exactCorrectness : Clause :=
  [unary "NOT" h, .call "EQUAL" (.cons lhs (.cons rhs .nil))]
private def firstClause : Clause := [f lhs, appliedLambda lhs, lhs]
private def afterClause : Clause := [f rhs, appliedLambda rhs, rhs]
private def firstOld : Goals := [firstClause, [kept], [kept]]
private def firstCurrent : Goals :=
  [exactCorrectness, h :: firstClause, afterClause, [kept], [kept]]

private def allOld : Goals := [firstClause, [kept], firstClause]
private def allCurrent : Goals :=
  [exactCorrectness, h :: firstClause, [h, kept], h :: firstClause, afterClause, [kept], afterClause]

private def claims (goals : Goals) : List Formula := (goalFormulas goals).getD []
private def ctx : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("F", 1), ("KEEP", 0)]
  axioms := sourceAxioms ++ claims firstCurrent ++ claims allCurrent
  theorems := sourceTheorems ++ [literal kept] ++ claims [h :: firstClause]

private def axiomProof (f : Formula) : Level1.Appeal := .node .axiom f [] .none
private def theoremProof (f : Formula) : Level1.Appeal := .node .theorem f [] .none
private def firstChildren : List Level1.Appeal :=
  ((claims firstCurrent).take 3).map axiomProof ++ [theoremProof (literal kept), axiomProof (literal kept)]
private def allChildren : List Level1.Appeal :=
  let fs := claims allCurrent
  (fs.take 3).map axiomProof ++ ((fs.drop 3).take 1).map theoremProof ++ (fs.drop 4).map axiomProof

example : sourceStepOk ctx .first extras firstOld firstCurrent = true := by decide
example : sourceStepOk ctx .all extras allOld allCurrent = true := by decide
example : sourceStepOk ctx .all extras [] [exactCorrectness] = true := by decide
example : sourceStepOk ctx .first extras [] [exactCorrectness] = false := by decide
example : sourceStepOk ctx .first extras firstOld
    [exactCorrectness, afterClause, h :: firstClause, [kept], [kept]] = false := by decide
example : sourceStepOk ctx .all extras allOld
    [exactCorrectness, h :: firstClause, afterClause, [h, kept], [kept], h :: firstClause, afterClause] =
    false := by decide
example : sourceStepOk ctx .all ⟨h, x, x⟩ [[kept]]
    [[unary "NOT" h, equalTerm x x], [h, kept], [kept]] = true := by decide

#guard match compileStep ctx .first extras firstOld firstCurrent firstChildren with
  | some (first :: .node .theorem a [] .none :: .node .axiom b [] .none :: []) =>
    some first.claim == clauseFormula firstClause && a == literal kept &&
      b == literal kept && first.checkTree ctx
  | _ => false

private def applicabilityMethod : Level1.Appeal → Option Level1.Method
  | .node .contraction _ [.node .cut _ [_, .node method _ [] .none] .none] .none => some method
  | _ => none

#guard match compileStep ctx .all extras allOld allCurrent allChildren with
  | some ([a, b, c] : List Level1.Appeal) =>
    matchesGoals allOld [a, b, c] && Level1.Appeal.checkForest ctx [a, b, c] &&
      applicabilityMethod a == some .axiom && applicabilityMethod c == some .theorem
  | _ => false

#guard match compileStep ctx .all extras [] [exactCorrectness] ((claims [exactCorrectness]).map axiomProof) with
  | some [] => true
  | _ => false

#guard (compileStep ctx .all extras allOld allCurrent allChildren.reverse).isNone
#guard (compileStep ctx .first extras firstOld firstCurrent
  ((claims firstCurrent).map (fun f => .node .theorem f [] .none))).isNone

private def missingEqualCases : Context :=
  { ctx with theorems := ctx.theorems.filter (· != equalNilOrTrue (.var "X") (.var "Y")) }
example : sourceStepOk missingEqualCases .first extras firstOld firstCurrent = true := by decide
#guard (compileStep missingEqualCases .first extras firstOld firstCurrent firstChildren).isNone

#print axioms sourceStepOk
#print axioms source_layout
#print axioms sourceObligations_iff
#print axioms compileStep
#print axioms compileStepWith_complete
#print axioms compileStepWith_checked
#print axioms compileStep_checked
#print axioms compileStepWith_derives

end Silmaril.Milawa.Level11.ConditionalEqsubst.Tests
