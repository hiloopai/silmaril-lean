module

public import Silmaril.Logic.Milawa.Level11.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.History

public section

namespace Silmaril.Milawa.Level11

/-- The concrete dispatcher walks any checked history in this tactic grammar
and returns a checked proof vector in the exact order of the original goals. -/
theorem Skeleton.compileHistory_complete {ctx : Context} (env : CompilerEnvironment ctx)
    {skeleton : Skeleton} {worlds : List World} (source : skeleton.sourceOk ctx worlds = true)
    (bridges : skeleton.bridgeOk ctx = true) (runtime : skeleton.runtimeSupported = true)
    (input : GoalVector ctx skeleton.goals) :
    ∃ output : GoalVector ctx skeleton.originalGoals,
      skeleton.compileHistory ctx (some env) input.proofs = some output.proofs :=
  Proofs.compileHistory_complete env source bridges runtime input

theorem compileCore_complete {ctx : Context} (env : CompilerEnvironment ctx) {input : Input}
    (source : input.sourceOk ctx = true) (bridges : input.skeleton.bridgeOk ctx = true)
    (runtime : input.skeleton.runtimeSupported = true)
    (checked : Level1.Appeal.checkForest ctx input.children = true) :
    ∃ proof, compileCore ctx (some env) input = some proof :=
  Proofs.compileCore_complete env source bridges runtime checked

theorem source_level_accepts_iff {ctx : Context} {input : Input} {claim : Formula} :
    sourceLevel.Accepts ctx input claim ↔ input.sourceOk ctx = true ∧
      Level1.Appeal.checkForest ctx input.children = true ∧ input.claim = claim :=
  Proofs.source_level_accepts_iff

theorem Tactic.backward_witness {ctx : Context} (ready : CompilerContext ctx)
    {tactic : Tactic} {old current : Goals} {worlds : List World} (oldOk : goalsOk ctx old = true)
    (currentOk : goalsOk ctx current = true) (source : tactic.sourceStepOk ctx old current worlds = true)
    (bridge : tactic.bridgeOk ctx old current = true) (children : GoalVector ctx current) :
    Nonempty (GoalVector ctx old) :=
  Proofs.backward_witness ready oldOk currentOk source bridge children

/-- Boolean source guards and checked ordered children give a checked vector
of the original goals in the same context, including for both SPLIT tags. -/
theorem Skeleton.history_witness {ctx : Context} (ready : CompilerContext ctx)
    {skeleton : Skeleton} {worlds : List World} (source : skeleton.sourceOk ctx worlds = true)
    (bridges : skeleton.bridgeOk ctx = true) (children : GoalVector ctx skeleton.goals) :
    Nonempty (GoalVector ctx skeleton.originalGoals) :=
  Proofs.history_witness ready source bridges children

theorem check_witness {ctx : Context} (ready : CompilerContext ctx)
    {input : Input} {claim : Formula} (accepted : sourceLevel.Accepts ctx input claim)
    (bridges : input.skeleton.bridgeOk ctx = true) :
    ∃ proof, Level1.level.Accepts ctx proof claim :=
  Proofs.check_witness ready accepted bridges

theorem check_sound {ctx : Context} (ready : CompilerContext ctx)
    {input : Input} {claim : Formula} {interpret : Interpretation}
    (accepted : sourceLevel.Accepts ctx input claim) (bridges : input.skeleton.bridgeOk ctx = true)
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret) :
    claim.Valid interpret := by
  obtain ⟨_, witness⟩ := check_witness ready accepted bridges
  exact Level1.check_sound witness compatible satisfies

end Silmaril.Milawa.Level11
