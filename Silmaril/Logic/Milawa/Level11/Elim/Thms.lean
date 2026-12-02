module

public import Silmaril.Logic.Milawa.Level11.Elim.Witness
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Elim.Compile

public section

namespace Silmaril.Milawa.Level11.Elim

open Level1 (Appeal)

variable {ctx : Context} {variant : Variant} {names : Names} {old current : Goals}
  {children prior : List Appeal} {env : Environment ctx}

theorem source_layout (guard : sourceStepOk ctx variant names old current = true) :
    nextGoals variant names old = some current :=
  Proofs.source_layout guard

theorem selection_valid {clause : Clause} {choice : Selection}
    (valid : namesOk names = true) (found : select names clause = some choice) :
    variableName choice.name = true ∧ variableName choice.carName = true ∧
      variableName choice.cdrName = true ∧ choice.carName ∉ clause.flatMap freeVars ∧
      choice.cdrName ∉ clause.flatMap freeVars ∧ choice.carName ≠ choice.cdrName :=
  Proofs.selection_valid valid found

theorem specialization_eq (choice : Selection) (clause : Clause)
    (aFresh : choice.carName ∉ clause.flatMap freeVars)
    (dFresh : choice.cdrName ∉ clause.flatMap freeVars) (distinct : choice.carName ≠ choice.cdrName) :
    (clauseFormula (generalized choice clause)).map (Formula.substitute (specializer choice)) =
      clauseFormula (clause.map (replaceTerm (.var choice.name) (reassembled (.var choice.name)))) :=
  Proofs.specialization_eq choice clause aFresh dFresh distinct

theorem sourceObligations_iff : sourceObligationsOk ctx = true ↔ SourceObligations ctx :=
  Proofs.obligations_iff

/-- Reconstruct the previous proof vector in the input context. -/
@[noinline] def compileStepWith (ctx : Context) (env : Environment ctx) (variant : Variant)
    (names : Names) (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  Proofs.compileStepWith ctx env variant names old current children

theorem compileStepWith_complete (env : Environment ctx)
    (source : sourceStepOk ctx variant names old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStepWith ctx env variant names old current children = some prior :=
  Proofs.compileStepWith_complete env source ordered checked

theorem compileStepWith_checked
    (result : compileStepWith ctx env variant names old current children = some prior) :
    sourceStepOk ctx variant names old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      FirstTail variant names old children prior :=
  Proofs.compileStepWith_checked result

theorem compileStepWith_derives
    (result : compileStepWith ctx env variant names old current children = some prior)
    {goal : Formula} (member : goal ∈ prior.map Appeal.claim) : Level1.Derives ctx goal :=
  Proofs.compileStepWith_derives result member

end Silmaril.Milawa.Level11.Elim
