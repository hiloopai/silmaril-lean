module

import Silmaril.Logic.Milawa.Level11.Wrapper.Thms
import Silmaril.Logic.Milawa.Level6.Context.Thms

namespace Silmaril.Milawa.Level11.Split.IntegrationTests

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def f (t : Term) : Term := unary "F" t
private def closed : Clause := [a, unary "NOT" a]
private def conditional : Clause := [f (ifTerm a b c)]
private def tail : Goals := [[d], [d]]
private def boundedRows : Goals := [[unary "NOT" a, f b], [a, f c]]
private def left : Formula := .por (literal (unary "NOT" a)) (literal (f b))
private def right : Formula := .por (literal a) (literal (f c))

private def ctx : Context where
  arities := Wrapper.fixedArities ++ [("F", 1)]
  axioms := Level6.Source.axiomGates ++ Induct.sourceAxioms ++ Fertilize.sourceAxioms ++
    ConditionalEqsubst.sourceAxioms ++ Elim.sourceAxioms ++ [literal d]
  theorems := Level6.Source.theoremGates ++ Induct.sourceTheorems ++ Fertilize.sourceTheorems ++
    ConditionalEqsubst.sourceTheorems ++ Elim.sourceTheorems ++ [left, right, literal d]

private def ready : CompilerContext ctx :=
  ⟨Wrapper.environment (worlds := []) (by decide +kernel),
    (Level6.checkContext_iff ctx).mp (by decide +kernel)⟩

private def ax (claim : Formula) : Level1.Appeal := .node .axiom claim [] .none
private def thm (claim : Formula) : Level1.Appeal := .node .theorem claim [] .none

private def history : Skeleton :=
  .step (conditional :: tail) (.splitFirst ⟨⟨false, 0, 0⟩, 0⟩)
    (.original (closed :: conditional :: tail))

private def input : Input where
  worlds := []
  method := "TACTIC.COMPILE-SKELETON"
  skeleton := .step (boundedRows ++ tail) (.splitAll ⟨⟨true, 1, 1⟩, [2, 1, 1]⟩) history
  children := [thm left, thm right, thm (literal d), ax (literal d)]
  claim := .por (literal a) (literal (unary "NOT" a))

example : sourceLevel.check ctx input = some input.claim := by decide +kernel

example : ∃ proof, Level1.level.Accepts ctx proof input.claim :=
  check_witness ready (input := input) (by
    change sourceLevel.check ctx input = some input.claim
    decide +kernel) (by decide +kernel)

example : sourceLevel.check ctx { input with children := input.children.reverse } = none :=
  by decide +kernel

example : sourceLevel.check ctx { input with children := thm (literal a) :: input.children.tail } =
    none := by decide +kernel

-- The conclusions and order still match, but this first appeal fails Level 1.
example : ({ input with children := ax left :: input.children.tail } : Input).sourceOk ctx =
    true := by decide +kernel
example : sourceLevel.check ctx { input with children := ax left :: input.children.tail } =
    none := by decide +kernel

-- The local acceptance computation needs no witness and reads no split memberships.
example : sourceLevel.check
    { ctx with axioms := [literal d], theorems := [left, right, literal d] } input =
    some input.claim := by decide +kernel

private def x : Term := .var "X"
private def u : Term := .var "U"
private def v : Term := .var "V"
private def destructorClause : Clause := [unary "CAR" x]
private def distributeClause : Clause := [f u, Fertilize.negativeEquality u v]
private def names : Elim.Names := [("X", ["CAR-X", "CDR-X"])]
private def mixedOld : Goals := [closed, conditional, destructorClause, distributeClause] ++ tail
private def mixedAfterFirst : Goals := [conditional, destructorClause, distributeClause] ++ tail
private def mixedAfterSplit : Goals := boundedRows ++ [destructorClause, distributeClause] ++ tail
private def mixedAfterElim : Goals := (Elim.nextGoals .all names mixedAfterSplit).getD []
private def mixedCurrent : Goals := Distribute.distributeGoals mixedAfterElim

-- Backward compilation first uses DISTRIBUTE and ELIM, then the two checked
-- Level 7 SPLIT witnesses, including a row discharged with zero children.
private def mixedHistory : Skeleton :=
  .step mixedCurrent .distributeAll
    (.step mixedAfterElim (.elim .all names)
      (.step mixedAfterSplit (.splitAll ⟨⟨true, 1, 1⟩, [2, 1, 1, 1, 1]⟩)
        (.step mixedAfterFirst (.splitFirst ⟨⟨false, 0, 0⟩, 0⟩) (.original mixedOld))))

private def mixedChildren : List Level1.Appeal :=
  let claims := (goalFormulas mixedCurrent).getD []
  (claims.take (claims.length - 2)).map ax ++ [thm (literal d), ax (literal d)]

private def mixedCtx : Context :=
  { ctx with axioms := ctx.axioms ++ mixedChildren.map Level1.Appeal.claim }

private def mixedReady : CompilerContext mixedCtx :=
  ⟨Wrapper.environment (worlds := []) (by decide +kernel),
    (Level6.checkContext_iff mixedCtx).mp (by decide +kernel)⟩

private def mixedInput : Input :=
  ⟨[], "TACTIC.COMPILE-SKELETON", mixedHistory, literal (unary "CAR" x), mixedChildren⟩

example : mixedAfterElim ≠ mixedAfterSplit ∧ mixedCurrent ≠ mixedAfterElim := by decide +kernel
example : sourceLevel.check mixedCtx mixedInput = some mixedInput.claim := by decide +kernel
example : mixedHistory.runtimeSupported = false := by decide +kernel

example : Nonempty (GoalVector mixedCtx mixedOld) :=
  Skeleton.history_witness mixedReady (skeleton := mixedHistory) (worlds := [])
    (by decide +kernel) (by decide +kernel) ⟨mixedChildren, by decide +kernel, by decide +kernel⟩

example : ∃ proof, Level1.level.Accepts mixedCtx proof mixedInput.claim :=
  check_witness mixedReady (input := mixedInput)
    (show sourceLevel.check mixedCtx mixedInput = some mixedInput.claim by decide +kernel)
    (by decide +kernel)

private def badRowsHistory : Skeleton :=
  .step (boundedRows ++ tail) (.splitAll ⟨⟨true, 1, 1⟩, [1, 2, 1]⟩) history
example : sourceLevel.check ctx { input with skeleton := badRowsHistory } = none :=
  by decide +kernel

#print axioms source_level_accepts_iff
#print axioms Tactic.backward_witness
#print axioms Skeleton.history_witness
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level11.Split.IntegrationTests
