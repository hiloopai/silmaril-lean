module

import Silmaril.Logic.Milawa.World.Thms

namespace Silmaril.Milawa.WorldTests

private def x : Term := .var "X"
private def app (name : String) : Term := .call name (.cons x .nil)
private def y : Term := .var "Y"
private def notTerm (term : Term) : Term := .call "NOT" (.cons term .nil)
private def nilTerm : Term := .quote .nil

private def rule : Rule :=
  ⟨"RULE", "OUTSIDE", [⟨app "H", .strong, true, 1⟩, ⟨y, .weak, false, 0⟩], "IFF",
    app "F", x, [app "SYNTAX-ONLY"], [app "CRITICAL"]⟩

private def hyp1Formula : Formula := .pnot (.pequal (notTerm (app "H")) nilTerm)
private def hyp2Formula : Formula := .pnot (.pequal (notTerm y) nilTerm)
private def relationFormula : Formula :=
  .pnot (.pequal (.call "IFF" (.cons (app "F") (.cons x .nil))) nilTerm)
private def ruleFormula : Formula := .por hyp1Formula (.por hyp2Formula relationFormula)

example : rule.formula = ruleFormula := by decide

private def theory : Theory := .node "F" .empty .empty [("OUTSIDE", [rule])]
private def definition : Definition := ⟨"F", ["X"], x⟩
private def world : World :=
  { index := 3, defs := [definition], theories := [("A", theory), ("A", .empty)],
    allrules := [rule] }
private def ctx : Context :=
  { arities := [("H", 1), ("F", 1), ("CRITICAL", 1), ("IFF", 2)],
    axioms := [.pequal (app "F") x], theorems := [ruleFormula] }

example : world.shapeOk = true := by decide
example : world.arityOk ctx = true := by decide
example : world.envOk ctx = true := by decide
example : world.arityOk { ctx with arities := [("H", 1), ("F", 1), ("IFF", 2)] } =
    false := by decide
example : world.envOk { ctx with axioms := [] } = false := by decide
example : world.envOk { ctx with theorems := [] } = false := by decide
example : { world with noexec := ["QUOTE"] }.shapeOk = false := by decide
private def badBucket : World :=
  { world with theories := [("A", .node "H" .empty .empty [("OUTSIDE", [rule])])] }
example : badBucket.shapeOk = false := by decide

example : world.theory "A" = theory := rfl
example : world.theory "MISSING" = .empty := rfl
example : World.find 3 [{ index := 0 }, world, { index := 3 }] = some world := rfl
example : World.resolve ctx 3 [world, { world with noexec := ["QUOTE"] }] = none := rfl

private def lambdaTerm : Term := .lambda ["X"] (app "F") (.cons y .nil)
private def quoteTerm : Term := .quote (.cons .truth .nil)

example : rule.leadingSymbol = "F" := rfl
example : ({ rule with lhs := x }).leadingSymbol = "NIL" := rfl
example : ({ rule with lhs := quoteTerm }).leadingSymbol = "NIL" := rfl
example : ({ rule with lhs := lambdaTerm }).leadingSymbol = "NIL" := rfl

private def nonCalls : Theory :=
  .node "NIL" .empty .empty [("OUTSIDE",
    [{ rule with lhs := x }, { rule with lhs := quoteTerm }, { rule with lhs := lambdaTerm }])]
example : nonCalls.shapeOk = true := by decide

example : definition.equation = .pequal (app "F") x := by decide
example : definition.shapeOk = true := by decide
example : ({ definition with body := y }).shapeOk = false := by decide
example : ({ definition with formals := ["X", "X"] }).shapeOk = false := by decide
example : ({ definition with formals := ["NIL"] }).shapeOk = false := by decide
example : ({ definition with name := "QUOTE" }).shapeOk = false := by decide
example : ({ definition with formals := ["Y"], body := lambdaTerm }).shapeOk = true := by decide
example : ({ definition with body := lambdaTerm }).shapeOk = false := by decide

example : world.arityOk { ctx with arities := [("H", 1), ("F", 2), ("CRITICAL", 1), ("IFF", 2)] } =
    false := by decide
example : world.envOk { ctx with axioms := [.pequal x (app "F")] } = false := by decide
example : world.envOk { ctx with theorems := [.por hyp2Formula (.por hyp1Formula relationFormula)] } =
    false := by decide
example : world.envOk { ctx with axioms := ruleFormula :: ctx.axioms, theorems := [] } =
    false := by decide

#print axioms Rule.leadingSymbol
#print axioms Rule.formula
#print axioms Definition.shapeOk
#print axioms World.shapeOk
#print axioms World.arityOk
#print axioms World.envOk
#print axioms World.find_first
#print axioms World.resolve_iff
#print axioms World.find_ok

end Silmaril.Milawa.WorldTests
