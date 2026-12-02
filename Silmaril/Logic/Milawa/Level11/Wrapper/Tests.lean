module

import Silmaril.Logic.Milawa.Level11.Wrapper.Thms
meta import Silmaril.Logic.Milawa.Level11.Wrapper.Thms

namespace Silmaril.Milawa.Level11.Wrapper.Tests

private def x : Term := .var "X"
private def generalizedTerm : Term := .var "V"
private def originalTerm : Term := unary "F" x
private def kept : Term := .call "KEPT" .nil

private def extras : Induct.Extras :=
  ⟨generalizedTerm, [unary "Q" generalizedTerm], [[[("V", .quote (.nat 0))]]]⟩

private def old : Skeleton := .original [[originalTerm], [kept]]
private def generalized : Skeleton :=
  .step [[generalizedTerm], [kept]] (.generalizeFirst originalTerm "V") old
private def currentGoals : Goals :=
  Induct.childGoals (literal generalizedTerm) extras ++ [[kept]]
private def inducted : Skeleton := .step currentGoals (.induct extras) generalized
private def current : Skeleton := .step currentGoals (.world .simpleChangeWorld) inducted

private def childClaims : List Formula := (goalFormulas currentGoals).getD []
private def definitionF : Definition := ⟨"F", ["X"], x⟩
private def ctx : Context where
  arities := fixedArities ++ [("F", 1), ("Q", 1), ("KEPT", 0)]
  definitions := [definitionF]
  axioms := Induct.sourceAxioms ++ [definitionF.equation] ++ childClaims
  theorems := Induct.sourceTheorems

private def input : Wrapper.Input where
  claim := literal originalTerm
  core := ⟨[], "TACTIC.COMPILE-SKELETON", current, literal originalTerm,
    childClaims.map (fun f => .node .axiom f [] .none)⟩

example : input.sourceOk ctx = true := by decide
example : Induct.builderOk ctx = false := by decide
example : Induct.FormulaAxioms.truthNotNil ∉ ctx.axioms := by decide
example : Induct.FormulaAxioms.equality (.var "X1") (.var "Y1") (.var "X2") (.var "Y2")
    ∉ ctx.axioms := by decide

#guard match compile ctx input with
  | some (root@(.node .instantiation claim [.node .induction inductionClaim ps _] _)) =>
      claim == input.claim && inductionClaim == literal generalizedTerm &&
        ps.map Level1.Appeal.claim == Induct.premises inductionClaim extras &&
        root.checkTree ctx
  | _ => false

#guard (compile ctx { input with claim := literal kept }).isNone
#guard (compile ctx { input with core := { input.core with children := input.core.children.reverse } }).isNone

private def missingTheorem : Context := { ctx with theorems := ctx.theorems.drop 1 }
example : input.core.sourceOk missingTheorem = true := by decide
example : input.sourceOk missingTheorem = false := by decide
#guard (compile missingTheorem input).isNone

private def badArity : Context := { ctx with arities := ("CONS", 0) :: ctx.arities }
example : input.core.sourceOk badArity = true := by decide
example : input.sourceOk badArity = false := by decide

private def missingEquation : Context := { ctx with axioms := Induct.sourceAxioms ++ childClaims }
example : input.core.sourceOk missingEquation = true := by decide
example : input.sourceOk missingEquation = false := by decide

private def unboundDefinition : Context :=
  let d : Definition := ⟨"F", ["X"], .var "Y"⟩
  { ctx with definitions := [d], axioms := d.equation :: ctx.axioms }
example : input.sourceOk unboundDefinition = false := by decide

#print axioms Induct.sourceObligations_iff
#print axioms Induct.sourceEnvironment
#print axioms Induct.compileStepWith_complete
#print axioms Induct.compileStepWith_checked
#print axioms Induct.compileStepWith_induction
#print axioms staticOk_iff
#print axioms Input.sourceOk
#print axioms Level11.compileCore_checked
#print axioms compile
#print axioms compile_checked
#print axioms compile_derives

end Silmaril.Milawa.Level11.Wrapper.Tests
