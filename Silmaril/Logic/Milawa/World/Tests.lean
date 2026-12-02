module

import Silmaril.Logic.Milawa.World.Thms

namespace Silmaril.Milawa.WorldTests

private def x : Term := .var "X"
private def app (name : String) : Term := .call name (.cons x .nil)
private def rule : Rule :=
  ⟨"RULE", "OUTSIDE", [⟨app "H", .strong, true, 1⟩], "IFF",
    app "F", x, [app "SYNTAX-ONLY"], [app "CRITICAL"]⟩
private def theory : Theory := .node "F" .empty .empty [("OUTSIDE", [rule])]
private def definition : Definition := ⟨"F", ["X"], x⟩
private def world : World :=
  { index := 3, defs := [definition], theories := [("A", theory), ("A", .empty)],
    allrules := [rule] }
private def ctx : Context :=
  { arities := [("H", 1), ("F", 1), ("CRITICAL", 1), ("IFF", 2)],
    axioms := [definition.equation], theorems := [rule.formula] }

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

#print axioms World.find_first
#print axioms World.resolve_iff
#print axioms World.find_ok

end Silmaril.Milawa.WorldTests
