module

public import Silmaril.Logic.Milawa.Level11.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.History

public section

namespace Silmaril.Milawa.Level11

/-- The concrete dispatcher walks any checked history in this tactic grammar
and returns a checked proof vector in the exact order of the original goals. -/
theorem Skeleton.compileHistory_complete {ctx : Context} (env : CompilerEnvironment ctx)
    {skeleton : Skeleton} (source : skeleton.sourceOk ctx = true)
    (bridges : skeleton.bridgeOk ctx = true) (input : GoalVector ctx skeleton.goals) :
    ∃ output : GoalVector ctx skeleton.originalGoals,
      skeleton.compileHistory ctx (some env) input.proofs = some output.proofs :=
  Proofs.compileHistory_complete env source bridges input

theorem compileCore_complete {ctx : Context} (env : CompilerEnvironment ctx) {input : Input}
    (source : input.sourceOk ctx = true) (bridges : input.skeleton.bridgeOk ctx = true)
    (checked : Level1.Appeal.checkForest ctx input.children = true) :
    ∃ proof, compileCore ctx (some env) input = some proof :=
  Proofs.compileCore_complete env source bridges checked

end Silmaril.Milawa.Level11
