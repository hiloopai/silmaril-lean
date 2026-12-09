module

import Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Thms
meta import Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Thms
import Silmaril.Logic.Milawa.Level1.Thms

namespace Silmaril.Milawa.Level4.LimsplitCutoff.Tests

open Formula (por)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .quote (.nat 1)
private def d : Term := .call "F" (.cons a .nil)
private def e : Term := .quote .nil

-- Give expected formulas independently of the cutoff clause helpers.
private def lit (x : Term) : Formula := .pnot (.pequal x (.quote (.symbol "NIL")))

private def step (todo done : List Term) (child claim : Formula) : Input :=
  ⟨methodName, claim, [child], some ⟨todo, done, true⟩⟩

private def seed (child : Formula) : Context :=
  { arities := [("F", 1)], axioms := [child] }

private def premise (f : Formula) : Level1.Appeal := .node .axiom f [] .none

private def witnessChecks (todo done : List Term) (child claim : Formula)
    (source : clauseFormula (done.reverse ++ todo) = some child)
    (target : splitGoal todo done = some claim)
    (checked : Level1.level.check (seed child) (premise child) = some child) : Bool :=
  let witness := build source target ⟨premise child, checked⟩
  Level1.level.check (seed child) witness.val == some claim

private def todoOnly := por (lit a) (lit b)
example : sourceOk (step [a, b] [] todoOnly todoOnly) = true := by decide
#guard witnessChecks [a, b] [] todoOnly todoOnly (by decide) (by decide) (by decide)

example : sourceOk (step [] [a] (lit a) (lit a)) = true := by decide
#guard witnessChecks [] [a] (lit a) (lit a) (by decide) (by decide) (by decide)

private def reverseChild := por (lit d) (por (lit c) (por (lit b) (lit a)))
private def reverseClaim := por (lit a) (por (lit b) (por (lit c) (lit d)))
example : sourceOk (step [] [a, b, c, d] reverseChild reverseClaim) = true := by decide
#guard witnessChecks [] [a, b, c, d] reverseChild reverseClaim (by decide) (by decide) (by decide)

private def commuteChild := por (lit b) (lit a)
example : sourceOk (step [a] [b] commuteChild todoOnly) = true := by decide
#guard witnessChecks [a] [b] commuteChild todoOnly (by decide) (by decide) (by decide)

private def mixedChild := por (lit e) (por (lit d) (por (lit c) todoOnly))
private def mixedClaim := por todoOnly (por (lit c) (por (lit d) (lit e)))
private def mixed := step [a, b] [c, d, e] mixedChild mixedClaim
example : sourceOk mixed = true := by decide
#guard witnessChecks [a, b] [c, d, e] mixedChild mixedClaim (by decide) (by decide) (by decide)

example : Level1.Derives (seed mixedChild) mixedClaim :=
  derives (input := mixed) (by decide) (by
    intro f mem
    have eq : f = mixedChild := by simpa [mixed, step] using mem
    subst f
    exact Level1.level_contract (input := premise mixedChild) (by
      unfold Level.Accepts
      decide))

private def duplicateChild := por (lit b) (por (lit a) (lit a))
private def duplicateClaim := por (lit a) (por (lit a) (lit b))
example : sourceOk (step [a] [a, b] duplicateChild duplicateClaim) = true := by decide
#guard witnessChecks [a] [a, b] duplicateChild duplicateClaim (by decide) (by decide) (by decide)

example : sourceOk { mixed with method := "CLAUSE.LIMSPLIT-CUTOFF-BLDR" } = false := by decide
example : sourceOk { mixed with extras := none } = false := by decide
example : sourceOk { mixed with premises := [] } = false := by decide
example : sourceOk { mixed with premises := [mixedChild, mixedChild] } = false := by decide
example : sourceOk { mixed with extras := some ⟨[a, b], [c, d, e], false⟩ } = false := by decide
example : sourceOk (step [] [] (lit a) (lit a)) = false := by decide

private def invalid := Term.var "T"
example : sourceOk (step [invalid] [] (lit invalid) (lit invalid)) = false := by decide
example : sourceOk (step [] [invalid] (lit invalid) (lit invalid)) = false := by decide

-- The high constructor in the pinned book puts the child formula in the claim field.
example : sourceOk { mixed with claim := mixedChild } = false := by decide
example : sourceOk { mixed with claim := por (lit a) (por (lit b) (por (lit c) (por (lit d) (lit e)))) }
    = false := by decide
example : sourceOk { mixed with premises := [por (lit c) (por (lit d) (por (lit e) todoOnly))] }
    = false := by decide

-- A missing arity can invalidate a child proof while its conclusion still matches the local guard.
private def unknown := Term.call "UNREGISTERED" .nil
example : sourceOk (step [unknown] [] (lit unknown) (lit unknown)) = true := by decide
example : Level1.level.check (seed (lit unknown)) (premise (lit unknown)) = none := by decide

#print axioms sourceOk
#print axioms sourceOk_iff
#print axioms build
#print axioms derives

end Silmaril.Milawa.Level4.LimsplitCutoff.Tests
