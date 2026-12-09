module

import Silmaril.Logic.Milawa.Level11.Split.Level7.Thms
import Silmaril.Logic.Milawa.Level6.Context.Thms

namespace Silmaril.Milawa.Level11.Split.Level7Adapter.Tests

open Level1 (Appeal)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def neg (t : Term) : Term := unary "NOT" t
private def ite (x y z : Term) : Term := .call "IF" (.ofList [x, y, z])
private def f (t : Term) : Term := unary "F" t

private def unlimited : Options := ⟨true, 0, 0⟩
private def bounded : Options := ⟨true, 1, 1⟩
private def noLift : Options := ⟨false, 0, 0⟩
private def oldClause : Clause := [f (ite a b c)]
private def splitRows : Goals := [[f b, neg a], [f c, a]]
private def boundedRows : Goals := [[neg a, f b], [a, f c]]
private def closedClause : Clause := [a, neg a]
private def duplicateTail : Goals := [[d], [d]]

example : (construction unlimited oldClause).goals = splitRows := by decide +kernel
example : (construction bounded oldClause).goals = boundedRows := by decide +kernel
example : (construction noLift oldClause).progress = false := by decide +kernel
example : (construction unlimited [a, a]).goals = [[a]] := by decide +kernel
example : (construction unlimited closedClause).goals = [] := by decide +kernel
example : (construction noLift [.quote .nil]).progress = false := by decide +kernel

-- One lift spends its budget before the second nested conditional is lifted.
example : (construction ⟨true, 1, 0⟩ [f (ite a (ite b c d) d)]).goals ≠
    (construction unlimited [f (ite a (ite b c d) d)]).goals := by decide +kernel

example : firstOk ⟨bounded, 2⟩ (oldClause :: duplicateTail) (splitRows ++ duplicateTail) = false :=
  by decide +kernel
example : firstOk ⟨unlimited, 2⟩ (oldClause :: [[d]]) splitRows = false := by decide +kernel
example : allOk ⟨unlimited, [2, 1, 0]⟩ [oldClause, closedClause, [d]] (splitRows ++ [[d]]) =
    false := by decide +kernel
example : allOk ⟨unlimited, [1]⟩ [[d]] [[d]] = false := by decide +kernel

private def left : Formula := .por (literal (f b)) (literal (neg a))
private def right : Formula := .por (literal (f c)) (literal a)
private def leftBounded : Formula := .por (literal (neg a)) (literal (f b))
private def rightBounded : Formula := .por (literal a) (literal (f c))

private def ctx : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1)]
    axioms := Level6.Source.axiomGates ++ [literal d]
    theorems := Level6.Source.theoremGates ++ [left, right, leftBounded, rightBounded, literal d] }

private theorem ready : Level6.SourceContext ctx :=
  (Level6.checkContext_iff ctx).mp (by decide +kernel)

private def entry (claim : Formula) : Appeal := .node .theorem claim [] .none
private def tail₁ := entry (literal d)
private def tail₂ := Appeal.node .axiom (literal d) [] .none

private def firstChildren : GoalVector ctx (splitRows ++ duplicateTail) :=
  ⟨[entry left, entry right, tail₁, tail₂], by decide +kernel, by decide +kernel⟩

example : ∃ prior : GoalVector ctx (oldClause :: duplicateTail), ∃ parent,
    RowWitness ctx unlimited oldClause [entry left, entry right] parent ∧
      prior.proofs = parent :: [tail₁, tail₂] := by
  obtain ⟨prior, clause, tail, parent, eq, row, tailEq⟩ :=
    first_witness (extras := ⟨unlimited, 2⟩) (old := oldClause :: duplicateTail)
      ready (by decide +kernel) (by decide +kernel) firstChildren
  have h := (List.cons.inj eq).1
  subst clause
  exact ⟨prior, parent, row, tailEq⟩

private def closedFirstChildren : GoalVector ctx [[d]] :=
  ⟨[tail₂], by decide +kernel, by decide +kernel⟩

example : ∃ prior : GoalVector ctx [closedClause, [d]], ∃ parent,
    RowWitness ctx unlimited closedClause [] parent ∧ prior.proofs = parent :: [tail₂] := by
  obtain ⟨prior, clause, tail, parent, eq, row, tailEq⟩ :=
    first_witness (extras := ⟨unlimited, 0⟩) (old := [closedClause, [d]])
      ready (by decide +kernel) (by decide +kernel) closedFirstChildren
  have h := (List.cons.inj eq).1
  subst clause
  exact ⟨prior, parent, row, tailEq⟩

private def allChildren : GoalVector ctx (boundedRows ++ duplicateTail) :=
  ⟨[entry leftBounded, entry rightBounded, tail₁, tail₂], by decide +kernel, by decide +kernel⟩

example : ∃ prior : GoalVector ctx [oldClause, closedClause, [d], [d]],
    List.Forall₂ (fun row parent => RowWitness ctx bounded row.1 row.2 parent)
      [(oldClause, [entry leftBounded, entry rightBounded]), (closedClause, []),
        ([d], [tail₁]), ([d], [tail₂])] prior.proofs := by
  obtain ⟨prior, _, _, ordered⟩ :=
    all_witness (extras := ⟨bounded, [2, 0, 1, 1]⟩) (old := [oldClause, closedClause, [d], [d]])
      ready (by decide +kernel) (by decide +kernel) allChildren
  exact ⟨prior, ordered⟩

#print axioms goals_eq
#print axioms first_ok_iff
#print axioms all_ok_iff
#print axioms sourceFacts_of_level6
#print axioms first_witness
#print axioms all_witness

end Silmaril.Milawa.Level11.Split.Level7Adapter.Tests
