module

import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs

namespace Silmaril.Milawa.Level10.Fail.Tests

open Level8 (binary literal truthTerm)
open Level10.Mixed

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def overflow : Term := binary "+" (.quote (.nat 1073741823)) (.quote (.nat 1))
private def terms : List Term := [overflow, x, y]
private def goal : Formula := .por (literal overflow) (.por (literal x) (literal y))
private def reversed : Formula := .por (literal y) (.por (literal x) (literal overflow))

private def world : World := { index := 7, depth := 1 }
private def shadow : World := { world with depth := 0 }
private def invalidShadow : World := { shadow with noexec := ["NIL"] }
private def ctx : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("+", 2)]
    axioms := Wrapper.Source.axiomGates ++ [goal, reversed, literal overflow, literal truthTerm]
    theorems := Wrapper.Source.theoremGates }

private def inherited8 : Level8.Mixed.Extras := .inherited (.inherited (.inherited .none))
private def leaf (claim : Formula) : Core := .node .axiom claim [] (.inherited (.inherited inherited8))

private def payload : Wrapper.PlanExtras Fail.Plan := ⟨7, ⟨terms⟩⟩
private def core (claim : Formula) (children : List Core) (e : Wrapper.PlanExtras Fail.Plan := payload) :
    Core :=
  .node Wrapper.localMethod claim children (.crewriteFail e)

private def envelope (tree : Core) (worlds : List World := [world, shadow]) : Appeal :=
  ⟨"LEVEL10.PROOFP", tree.claim, [], some ⟨[], worlds, tree⟩⟩

private def step := sourceStep ctx [world, shadow] [] Wrapper.localMethod
private def input := envelope (core goal [leaf goal])

example : Level8.clause terms = some goal := by decide +kernel
example : World.find 7 [world, shadow] = some world := rfl
example : proofp ctx input = true := by decide +kernel
example : ∃ witness, Level1.level.Accepts ctx witness goal :=
  check_witness (input := input) (accepts_iff.mpr ⟨by decide +kernel, rfl⟩)

private def child : Level1.Appeal := .node .axiom goal [] .none
example : Fail.build ctx [world, shadow] 7 payload.plan goal [child] = some child := rfl
example : Level1.level.Accepts ctx child goal := Level1.accepts_iff.2 ⟨by decide +kernel, rfl⟩

-- A singleton with this arithmetic term fails reached live GROUND.
-- The supplied FAIL plan forwards its original-clause proof.
private def overflowGoal := literal overflow
private def overflowFast : Live.Plan := ⟨⟨[overflow], [overflow], "DEFAULT", []⟩, none⟩
private def fastTree : Core :=
  .node Wrapper.localMethod overflowGoal [leaf overflowGoal] (.crewrite ⟨7, overflowFast⟩)
#guard !(proofp ctx (envelope fastTree))
#guard proofp ctx (envelope (core overflowGoal [leaf overflowGoal] ⟨7, ⟨[overflow]⟩⟩))

-- A supplied FAIL may also name a clause that live rewriting closes.
private def truthGoal := literal truthTerm
private def truthFast : Live.Plan := ⟨⟨[truthTerm], [], "DEFAULT", []⟩, none⟩
#guard proofp ctx (envelope (.node Wrapper.localMethod truthGoal [] (.crewrite ⟨7, truthFast⟩)))
#guard proofp ctx (envelope (core truthGoal [leaf truthGoal] ⟨7, ⟨[truthTerm]⟩⟩))

-- Child count and exact original-clause bracketing are local checks.
example : step goal [] (.crewriteFail payload) = false := by decide +kernel
example : step goal [goal, goal] (.crewriteFail payload) = false := by decide +kernel
example : step goal [reversed] (.crewriteFail payload) = false := by decide +kernel
example : step reversed [reversed] (.crewriteFail payload) = false := by decide +kernel
example : step goal [goal] (.crewriteFail ⟨7, ⟨[]⟩⟩) = false := by decide +kernel
example : step goal [goal] (.crewriteFail { payload with worldIndex := 8 }) = false := by decide +kernel
example : sourceStep ctx [world] [] .axiom goal [goal] (.crewriteFail payload) = false := by decide +kernel

private def malformed : Term := .var "NIL"
example : step (literal malformed) [literal malformed] (.crewriteFail ⟨7, ⟨[malformed]⟩⟩) = false :=
  by decide +kernel
example : sourceStep { ctx with arities := ("+", 1) :: ctx.arities } [world] []
    Wrapper.localMethod goal [goal] (.crewriteFail payload) = false := by decide +kernel

-- World existence is local. The envelope validates every supplied world.
example : sourceStep ctx [world, invalidShadow] [] Wrapper.localMethod
    goal [goal] (.crewriteFail payload) = true := by decide +kernel
example : proofp ctx (envelope (core goal [leaf goal]) [world, invalidShadow]) = false := by decide +kernel
example : proofp ctx (envelope (core goal [leaf goal]) []) = false := by decide +kernel

-- The recursive child uses the caller's context and active dispatcher.
example : proofp { ctx with axioms := ctx.axioms.erase goal } input = false := by decide +kernel
example : proofp ctx (envelope (core goal [core goal [leaf goal]])) = true := by decide +kernel
example : proofp ctx (envelope (core goal [core goal [leaf goal] { payload with worldIndex := 8 }])) =
    false := by decide +kernel

#print axioms Fail.claimsGuard_iff
#print axioms Fail.derives_of_guard
#print axioms Fail.build_from_claims
#print axioms step_crewriteFail
#print axioms Level10.Wrapper.step_derives
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level10.Fail.Tests
