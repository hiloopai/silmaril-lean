module

public import Silmaril.Logic.Milawa.Level11.Fertilize.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Fertilize.Compile

public section

namespace Silmaril.Milawa.Level11.Fertilize

open Level1 (Appeal)

/-- Reconstruct and check the previous FERTILIZE goals in the input context. -/
def compileStep (ctx : Context) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Option (List Appeal) :=
  Proofs.compileStep ctx extras old current children

variable {ctx : Context} {extras : Extras} {old current : Goals} {children prior : List Appeal}

theorem compileStep_checked (compiled : compileStep ctx extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧ builderOk ctx = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      ∃ first, prior = first :: children.drop 1 :=
  Proofs.compileStep_checked compiled

theorem compileStep_derives (compiled : compileStep ctx extras old current children = some prior)
    {goal : Formula} (member : goal ∈ prior.map Appeal.claim) : Level1.Derives ctx goal :=
  Proofs.compileStep_derives compiled member

end Silmaril.Milawa.Level11.Fertilize
