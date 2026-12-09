module

import Silmaril.Logic.Milawa.Level11.Distribute.Thms
meta import Silmaril.Logic.Milawa.Level11.Distribute.Compiler.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level11
open Silmaril.Milawa.Level11.Distribute
open Silmaril.Milawa.Level11.Fertilize (negativeEquality)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def f : Term → Term := unary "F"

private def type1 : Clause :=
  [negativeEquality (f y) x, f x, negativeEquality x (f z), negativeEquality z (f y)]
private def type1Result : Clause :=
  [negativeEquality (f y) (f z), f (f z), negativeEquality (f z) (f z), negativeEquality z (f y)]
private def type2 : Clause := [f x, negativeEquality (f y) x, negativeEquality (f z) x]
private def type2Result : Clause := [f (f y), negativeEquality (f y) (f y), negativeEquality (f z) (f y)]

example : distributeClause type1 = type1Result := by decide
example : distributeClause type2 = type2Result := by decide
example : firstOfKind .type2 type1 = some ⟨x, f y⟩ := by rfl
example : firstOfKind .type1 type2 = none := by rfl

-- Free occurrences block selection. The bodies of applied lambdas have their own scope.
private def bound : Term := .lambda ["X"] x (.ofList [y])
private def actual : Term := .lambda ["X"] x (.ofList [x])
private def changedActual : Term := .lambda ["X"] x (.ofList [bound])
example : distributeClause [negativeEquality x (f x), negativeEquality (f x) x] =
    [negativeEquality x (f x), negativeEquality (f x) x] := by decide
example : distributeClause [negativeEquality x bound, actual] =
    [negativeEquality bound bound, changedActual] := by decide
example : (candidate .type1 (unary "NOT" (unary "EQUAL" x))).isNone = true := by decide
example : (candidate .type2 (.call "NOT" (.ofList [negativeEquality (f z) x, y]))).isNone = true := by decide
example : (candidate .type1 (negativeEquality (.var "T") y)).isNone = true := by decide

private def firstFixed : ClauseSpine := ⟨[y], .symbol "END"⟩
private def secondFixed : ClauseSpine := ⟨[y], .nat 7⟩
private def old : GoalSpines := [⟨type1, .nat 3⟩, firstFixed, ⟨type2, .nil⟩, secondFixed]
private def current : GoalSpines := [⟨type1Result, .nil⟩, firstFixed, ⟨type2Result, .nil⟩, secondFixed]

example : distribute old = current := by decide
example : advance old = some current := by decide
example : (advance [firstFixed, secondFixed]).isNone = true := by decide
example : (advance []).isNone = true := by decide
example : sourceOk tag .nil [firstFixed, secondFixed] [firstFixed, secondFixed] = true := by decide
example : sourceOk tag .nil [] [] = true := by decide
example : sourceOk tag .nil old current.reverse = false := by decide
example : sourceOk tag .nil old [⟨type1Result, .nat 3⟩, firstFixed, ⟨type2Result, .nil⟩, secondFixed] =
    false := by decide
example : sourceOk tag .nil old [⟨type1Result, .nil⟩, secondFixed, ⟨type2Result, .nil⟩, firstFixed] =
    false := by decide
example : sourceOk "FERTILIZE" .nil old current = false := by decide
example : sourceOk tag (.nat 0) old current = false := by decide

private def firstClaim : Formula := (clauseFormula type1Result).getD (literal x)
private def secondClaim : Formula := (clauseFormula type2Result).getD (literal x)
private def ctx : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("F", 1)]
    axioms := sourceAxioms ++ [firstClaim, literal y, secondClaim]
    theorems := sourceTheorems ++ [literal y] }

private def proofs : List Level1.Appeal :=
  [.node .axiom firstClaim [] .none, .node .axiom (literal y) [] .none,
   .node .axiom secondClaim [] .none, .node .theorem (literal y) [] .none]

private def fixedProofOrder (out : GoalVector ctx (terms old)) : Bool :=
  match out.proofs with
  | [_, .node .axiom _ [] .none, _, .node .theorem _ [] .none] => true
  | _ => false

#guard (compileStep ctx tag .nil old current proofs).any fixedProofOrder
#guard (compileStep ctx tag .nil old current proofs.reverse).isNone
#guard (compileStep ctx tag .nil old current (proofs ++ proofs)).isNone
#guard (compileStep ctx tag .nil old current
  (.node .theorem firstClaim [] .none :: proofs.drop 1)).isNone
#guard (compileStep { ctx with theorems := ctx.theorems.drop 1 } tag .nil old current proofs).isNone
#guard (compileStep { ctx with arities := ("EQUAL", 3) :: ctx.arities } tag .nil old current proofs).isNone
#guard (compileStep { ctx with arities := ctx.arities ++ [("EQUAL", 3)] } tag .nil old current proofs).isSome
#guard (compileStep ctx tag .nil [⟨[], .nil⟩] [⟨[], .nil⟩] []).isNone
#guard (compileStep ctx tag .nil [] [] []).isSome
#guard sourceAxioms.all (fun f => !builderOk { ctx with axioms := ctx.axioms.filter (· != f) })
#guard sourceTheorems.all (fun f => !builderOk { ctx with theorems := ctx.theorems.filter (· != f) })
#guard !builderOk { ctx with arities := ("NOT", 2) :: ctx.arities }

private def lambdaOld := ofGoals [[negativeEquality x bound, actual]]
private def lambdaClause := [negativeEquality bound bound, changedActual]
private def lambdaCurrent := ofGoals [lambdaClause]
private def lambdaClaim := (clauseFormula lambdaClause).getD (literal x)
#guard (compileStep { ctx with axioms := lambdaClaim :: ctx.axioms } tag .nil lambdaOld lambdaCurrent
  [.node .axiom lambdaClaim [] .none]).isSome

example : ∃ output : GoalVector ctx (terms old), compileStep ctx tag .nil old current proofs = some output :=
  compileStep_complete (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms candidate_iff
#print axioms first_iff
#print axioms select_iff
#print axioms advance_iff
#print axioms sourceOk_iff
#print axioms builderOk_iff
#print axioms terms_ofGoals
#print axioms terms_distribute
#print axioms compileClauseWith_unchanged
#print axioms compileClausesWith_position
#print axioms compileStepWith_complete
#print axioms compileStep_complete
#print axioms Fertilize.compileStepWith_checked
#print axioms Fertilize.compileStepWith_complete
