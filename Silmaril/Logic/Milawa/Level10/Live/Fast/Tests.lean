module

import Silmaril.Logic.Milawa.Level10.Live.Fast.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
meta import Silmaril.Logic.Milawa.Level10.Live.Fast.Defs
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs

namespace Silmaril.Milawa.Level10.Live.Fast.Tests

open Level8 (Hypbox literal truthTerm)
open ClauseRewrite.Live (Control forceTrace)

private def a : Term := .var "A"
private def z : Term := .var "Z"
private def x : Term := .var "X"
private def unary (name : String) (arg : Term) : Term := .call name (.cons arg .nil)
private def target := unary "F" a
private def rule : Rule :=
  ⟨"FORCING", "OUTSIDE", [⟨x, .weak, false, 0⟩, ⟨x, .weak, false, 0⟩], "IFF",
    unary "F" x, x, [], []⟩
private def world : World :=
  { index := 3, blimit := 1, forcingp := true
    theories := [("LIVE", .node "F" .empty .empty [("OUTSIDE", [rule])])] }
private def ctx : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1)]
    axioms := Wrapper.Source.axiomGates
    theorems := rule.formula :: Wrapper.Source.theoremGates }
private def ctrl := Control.fromWorld ctx world "LIVE"
private def forced (box : Hypbox) : Formula := (forceTrace box a).formula

private def openGoal := Formula.por (literal target) (.por (literal z) (literal target))
private def openResidual := Formula.por (literal a) (.por (literal z) (literal a))
private def early := forced ⟨[z, target], []⟩
private def late := forced ⟨[], [z, a]⟩
private def openFields : PlanFields := ⟨[target, z, target], [a, z, a], "LIVE", [late, early]⟩
private def openExpected : Summary := ⟨false, [a, z, a], [late, late, early, early]⟩

#guard Fast.sweep ctrl openFields.original [] [] == some openExpected
#guard Mixed.crewriteGuard [world] ctx openGoal [openResidual, late, early] ⟨3, ⟨openFields, none⟩⟩
#guard !(Mixed.crewriteGuard [world] ctx openGoal [openResidual, early, late] ⟨3, ⟨openFields, none⟩⟩)
#guard !(Mixed.crewriteGuard [world] ctx openGoal [openResidual, late, early]
  ⟨3, ⟨{ openFields with forced := openExpected.forced }, none⟩⟩)

private def closedGoal := Formula.por (literal target) (literal truthTerm)
private def beforeClose := forced ⟨[truthTerm], []⟩
private def closed : PlanFields := ⟨[target, truthTerm], [], "LIVE", [beforeClose]⟩

-- A later closing step retains forces from the earlier step and leaves
-- no residual slot. Duplicates remain in the computation result.
#guard Fast.sweep ctrl closed.original [] [] == some ⟨true, [], [beforeClose, beforeClose]⟩
#guard Mixed.crewriteGuard [world] ctx closedGoal [beforeClose] ⟨3, ⟨closed, none⟩⟩
#guard !(Mixed.crewriteGuard [world] ctx closedGoal [literal truthTerm, beforeClose] ⟨3, ⟨closed, none⟩⟩)

-- The stored prime is in the sweep's reversed done order even if each
-- position is unchanged. The compiler guard does not require progress.
private def unchanged : PlanFields := ⟨[a, z], [z, a], "LIVE", []⟩
private def unchangedGoal := Formula.por (literal a) (literal z)
private def unchangedResidual := Formula.por (literal z) (literal a)
#guard Fast.sweep ctrl unchanged.original [] [] == some ⟨false, [z, a], []⟩
#guard Mixed.crewriteGuard [world] ctx unchangedGoal [unchangedResidual] ⟨3, ⟨unchanged, none⟩⟩
#guard !(Mixed.crewriteGuard [world] ctx unchangedGoal [unchangedGoal] ⟨3, ⟨unchanged, none⟩⟩)

#print axioms sweep_projection
#print axioms summary_of_compute
#print axioms structure_of_compute
#print axioms claimsGuard_iff

end Silmaril.Milawa.Level10.Live.Fast.Tests
