module

public import Silmaril.Logic.Milawa.Level11.Fertilize.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Fertilize.Compile

public section

namespace Silmaril.Milawa.Level11.Fertilize

open Level1 (Appeal)

theorem sourceObligations_iff {ctx : Context} :
    sourceObligationsOk ctx = true ↔ SourceObligations ctx :=
  Proofs.obligations_iff

/-- Reconstruct a checked previous vector from the wrapper's exact facts. -/
@[noinline] def compileStepWith (ctx : Context) (env : Environment ctx) (extras : Extras)
    (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  Proofs.compileStepWith ctx env extras old current children

/-- Reconstruct and check the previous FERTILIZE goals in the input context. -/
def compileStep (ctx : Context) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Option (List Appeal) :=
  Proofs.compileStep ctx extras old current children

variable {ctx : Context} {extras : Extras} {old current : Goals} {children prior : List Appeal}

theorem compileStepWith_complete (env : Environment ctx)
    (source : sourceStepOk ctx extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStepWith ctx env extras old current children = some prior :=
  Proofs.compileStepWith_complete env source ordered checked

theorem compileStepWith_checked {env : Environment ctx}
    (compiled : compileStepWith ctx env extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      (∃ first, prior = first :: children.drop 1) :=
  Proofs.compileStepWith_checked compiled

theorem compileStep_checked (compiled : compileStep ctx extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧ builderOk ctx = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      ∃ first, prior = first :: children.drop 1 :=
  Proofs.compileStep_checked compiled

theorem compileStep_derives (compiled : compileStep ctx extras old current children = some prior)
    {goal : Formula} (member : goal ∈ prior.map Appeal.claim) : Level1.Derives ctx goal :=
  Proofs.compileStep_derives compiled member

end Silmaril.Milawa.Level11.Fertilize
