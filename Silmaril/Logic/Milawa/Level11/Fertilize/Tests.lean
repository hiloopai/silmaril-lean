module

import Silmaril.Logic.Milawa.Level11.Fertilize.Thms
meta import Silmaril.Logic.Milawa.Level11.Fertilize.Thms

namespace Silmaril.Milawa.Level11.Fertilize.Tests

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def eq (a b : Term) : Term := .call "EQUAL" (Arguments.ofList [a, b])
private def f (a b : Term) : Term := .call "F" (Arguments.ofList [a, b])
private def neq (a b : Term) : Term := unary "NOT" (eq a b)
private def kept : Term := .call "KEPT" .nil
private def lambda (actual : Term) : Term :=
  let nested := Term.lambda ["Z"] (f (.var "Z") (.var "Z")) (Arguments.ofList [x])
  .lambda ["X"] nested (Arguments.ofList [actual])

private def extras : Extras := ⟨x, y⟩
private def forward : Goals := [[f x y, neq x y, lambda x], [kept]]
private def reverseHyp : Goals := [[f x y, neq y x, lambda x], [kept]]
private def current : Goals := [[f y y, neq y y, lambda y], [kept]]

private def claims : List Formula := (goalFormulas current).getD []
private def ctx : Context where
  arities := [("EQUAL", 2), ("NOT", 1), ("F", 2), ("KEPT", 0)]
  axioms := sourceAxioms ++ claims.take 1
  theorems := sourceTheorems ++ [literal kept]

private def children : List Level1.Appeal :=
  (claims.take 1).map (fun f => .node .axiom f [] .none) ++
    [.node .theorem (literal kept) [] .none]

example : sourceStepOk ctx extras forward current = true := by decide
example : sourceStepOk ctx extras reverseHyp current = true := by decide
example : sourceStepOk ctx extras forward [[f y y, lambda y, neq y y], [kept]] = false := by decide
example : sourceStepOk ctx extras [[f x y, eq x y, lambda x], [kept]] current = false := by decide
example : sourceStepOk ctx extras forward current.reverse = false := by decide
example : shapeOk extras [] [] = false := by decide
example : shapeOk ⟨x, x⟩ forward forward = false := by decide

private def resultOk (source : Goals) (result : Option (List Level1.Appeal)) : Bool :=
  match result with
  | some (head :: [.node .theorem tail [] .none]) =>
      goalFormulas source == some [head.claim, tail] &&
        tail == literal kept && head.checkTree ctx && !ctx.axioms.contains head.claim
  | _ => false

#guard resultOk forward (compileStep ctx extras forward current children)
#guard resultOk reverseHyp (compileStep ctx extras reverseHyp current children)
#guard (compileStep ctx extras forward current children.reverse).isNone
#guard (compileStep ctx extras forward current
  (children.take 1 ++ [.node .axiom (literal kept) [] .none])).isNone

private def missingTheorem : Context := { ctx with theorems := ctx.theorems.drop 1 }
example : sourceStepOk missingTheorem extras forward current = true := by decide
#guard (compileStep missingTheorem extras forward current children).isNone

-- The guard permits the same source and replacement when the hypothesis is present.
private def unchanged : Goals := [[neq x x, f x y]]
example : sourceStepOk ctx ⟨x, x⟩ unchanged unchanged = true := by decide

#print axioms shapeOk
#print axioms envOk
#print axioms sourceStepOk
#print axioms builderOk
#print axioms sourceObligations_iff
#print axioms compileStepWith_complete
#print axioms compileStepWith_checked
#print axioms compileStep
#print axioms compileStep_checked
#print axioms compileStep_derives

end Silmaril.Milawa.Level11.Fertilize.Tests
