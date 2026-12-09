module

public import Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Witness
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.ConditionalEqsubst.Compile

public section

namespace Silmaril.Milawa.Level11.ConditionalEqsubst

open Level1 (Appeal)

variable {ctx : Context} {variant : Variant} {extras : Extras} {old current : Goals}
  {children prior : List Appeal} {env : Environment ctx}

theorem source_layout (guard : sourceStepOk ctx variant extras old current = true) :
    nextGoals variant extras old = some current :=
  Proofs.source_layout guard

theorem sourceObligations_iff : sourceObligationsOk ctx = true ↔ SourceObligations ctx :=
  Proofs.obligations_iff

/-- Compile using the exact builder facts supplied by the wrapper. -/
@[noinline] def compileStepWith (ctx : Context) (env : Environment ctx) (variant : Variant)
    (extras : Extras) (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  Proofs.compileStepWith ctx env variant extras old current children

def compileStep (ctx : Context) (variant : Variant)
    (extras : Extras) (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  Proofs.compileStep ctx variant extras old current children

theorem compileStepWith_complete (env : Environment ctx)
    (source : sourceStepOk ctx variant extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStepWith ctx env variant extras old current children = some prior :=
  Proofs.compileStepWith_complete env source ordered checked

theorem compileStepWith_checked
    (result : compileStepWith ctx env variant extras old current children = some prior) :
    sourceStepOk ctx variant extras old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      SourceSelection variant extras old children ∧
      (variant = .first → prior.drop 1 = children.drop 3) :=
  Proofs.compileStepWith_checked result

theorem compileStep_checked
    (result : compileStep ctx variant extras old current children = some prior) :
    builderOk ctx = true ∧ sourceStepOk ctx variant extras old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      SourceSelection variant extras old children ∧
      (variant = .first → prior.drop 1 = children.drop 3) :=
  Proofs.compileStep_checked result

theorem compileStepWith_derives
    (result : compileStepWith ctx env variant extras old current children = some prior)
    {goal : Formula} (member : goal ∈ prior.map Appeal.claim) : Level1.Derives ctx goal :=
  Proofs.compileStepWith_derives result member

end Silmaril.Milawa.Level11.ConditionalEqsubst
