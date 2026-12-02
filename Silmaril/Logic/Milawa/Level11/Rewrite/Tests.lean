module

import Silmaril.Logic.Milawa.Level11.Rewrite.Thms

namespace Silmaril.Milawa.Level11.Rewrite.Tests

open Level1 (Appeal)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def a : Formula := .pequal x y
private def b : Formula := .pequal x z
private def ca : Term := Level10.binary "EQUAL" x y
private def cb : Term := Level10.binary "EQUAL" x z
private def aClause : Clause := [ca]
private def bClause : Clause := [cb]

private def axiomOf (claim : Formula) : Appeal := .node .axiom claim [] .none
private def theoremOf (claim : Formula) : Appeal := .node .theorem claim [] .none

private def env : Context where
  arities := [("EQUAL", 2)]
  axioms := [Level10.equalWhenDiff, literal ca, literal cb, literal y, literal x]
  theorems := [literal ca]

private def closed : PlanView := .progressed [x] none [a]
private def withPrime : PlanView := .progressed [z] (some aClause) [a, b]
private def failed : PlanView := .failed [y]
private def plans : List PlanView := [withPrime, failed, closed]

example : crewriteFirstProjectionOk .atomic closed [[x], aClause] [aClause, aClause] = true :=
  by decide
example : crewriteFirstProjectionOk .atomic closed [[x], [y]] [aClause, [y]] = false := by decide
example : crewriteFirstProjectionOk .atomic failed [[y]] [[y]] = false := by decide
example : crewriteFirstProjectionOk .atomic withPrime [[z], [y]]
    [aClause, [y], aClause, bClause] = true := by decide
example : crewriteFirstProjectionOk .atomic (.progressed [x] none [.pnot a]) [[x]] [] = false :=
  by decide
example : forcedAll plans = [b, a] := by decide
example : crewriteAllProjectionOk .atomic plans [[z], [y], [x]]
    [aClause, [y], bClause, aClause] = true := by decide
example : crewriteAllProjectionOk .atomic plans [[z], [y], [x]]
    [aClause, [y], aClause, bClause] = false := by decide
example : crewriteAllProjectionOk .atomic [failed] [[y]] [[y]] = false := by decide

private def closedParts (ctx : Context) :
    Option (PlanInput ctx closed × GoalVector ctx [aClause]) := do
  let input ← GoalVector.check ctx (closed.prime.toList ++ [aClause, aClause])
    [theoremOf (literal ca), axiomOf (literal ca)]
  prepareCrewriteFirst .atomic closed [aClause] [aClause] input

private def methods (proofs : List Appeal) : List Level1.Method :=
  proofs.map fun (.node method _ _ _) => method

private def closedOutput : Option (List Level1.Method × List Formula) := do
  let (row, tail) ← closedParts env
  let assigned ← row.bind
  if assigned.residual.isSome then none else
    some (methods tail.proofs, assigned.forced.map Appeal.claim)

-- Identical clause claims in two positions have different appeal trees.
-- The untouched proof is the theorem leaf while the forced proof comes from the axiom leaf.
example : closedOutput = some ([.theorem], [a]) := by decide
example : (closedParts { env with axioms := [literal ca] }).isSome = false := by decide

private def allOutput : Option (List (Option Formula × List Formula)) := do
  let input ← GoalVector.check env (residuals plans ++ [bClause, aClause])
    [theoremOf (literal ca), axiomOf (literal y), axiomOf (literal cb), axiomOf (literal ca)]
  let .cons first (.cons middle (.cons last .nil)) ← prepareCrewriteAll .atomic plans [bClause, aClause] input
    | none
  let first ← first.bind
  let middle ← middle.bind
  let last ← last.bind
  return [first, middle, last].map fun row =>
    (row.residual.map Appeal.claim, row.forced.map Appeal.claim)

-- A closed plan consumes no residual. A failed plan consumes its original clause.
-- The global B,A vector becomes A,B for the first row and A for the last.
example : allOutput = some [(some (literal ca), [a, b]), (some (literal y), []), (none, [a])] :=
  by decide

example : urewriteFirstProjectionOk aClause [[x], aClause] [aClause, aClause] = true := by decide
example : urewriteFirstProjectionOk aClause [[x], aClause] [aClause, [y]] = false := by decide
example : urewriteAllProjectionOk [aClause, [y]] [[x], [z]] [aClause, [y]] = true := by decide
example : urewriteAllProjectionOk [aClause] [[x], [z]] [aClause] = false := by decide

private def urewriteProofs : Option (List Level1.Method) := do
  let input ← GoalVector.check env [aClause, aClause]
    [theoremOf (literal ca), axiomOf (literal ca)]
  return methods (partitionUrewriteAll [[x], [z]] [aClause, aClause] rfl input).residualProofs

example : urewriteProofs = some [.theorem, .axiom] := by decide

#print axioms GoalVector.split_join_proofs
#print axioms crewriteFirstProjection_iff
#print axioms crewriteAllProjection_iff
#print axioms partitionFirst_proofs
#print axioms prepareCrewriteFirst_untouched
#print axioms rebuildFirst_tail
#print axioms planInput_bind_complete
#print axioms routePlans_complete
#print axioms prepareCrewriteAll_complete
#print axioms partitionUrewriteAll_ordered
#print axioms Level10.lowerAtomicForcedList_spec

end Silmaril.Milawa.Level11.Rewrite.Tests
