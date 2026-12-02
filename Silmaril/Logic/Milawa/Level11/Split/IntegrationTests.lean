module

import Silmaril.Logic.Milawa.Level11.Thms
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
  arities := [("IF", 3), ("EQUAL", 2), ("IFF", 2), ("NOT", 1), ("F", 1)]
  axioms := Level6.Source.axiomGates ++ [Bridge.Source.equalWhenDiff.formula, literal d]
  theorems := Level6.Source.theoremGates ++
    [Bridge.Source.ifWhenSame.formula, Bridge.Source.notWhenNotNil.formula, left, right, literal d]

private theorem ready : CompilerContext ctx :=
  ⟨(Level6.checkContext_iff ctx).mp (by decide +kernel), by decide +kernel, by decide +kernel⟩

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
    decide +kernel)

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

#print axioms source_level_accepts_iff
#print axioms Tactic.backward_witness
#print axioms Skeleton.history_witness
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level11.Split.IntegrationTests
