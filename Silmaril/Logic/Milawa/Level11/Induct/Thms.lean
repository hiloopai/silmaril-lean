module

public import Silmaril.Logic.Milawa.Level11.Induct.Witness
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Induct.Compile

public section

namespace Silmaril.Milawa.Level11.Induct

open Level1 (Appeal)

theorem sourceObligations_iff {ctx : Context} :
    sourceObligationsOk ctx = true ↔ SourceObligations ctx := by
  simp only [sourceObligationsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.axioms, h.theorems⟩⟩

@[noinline] def sourceEnvironment {ctx : Context} (ifArity : ctx.hasArity "IF" 3 = true)
    (equalArity : ctx.hasArity "EQUAL" 2 = true)
    (obligations : SourceObligations ctx) : FormulaEnvironment ctx :=
  Proofs.sourceEnvironment ifArity equalArity obligations

/-- Compile one INDUCT transition in the given context. Children must prove the
exact current goal vector. The returned vector proves the previous goals. -/
def compileStep (ctx : Context) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Option (List Appeal) :=
  Proofs.compileStep ctx extras old current children

/-- Compile using already supplied wrapper facts. -/
def compileStepWith (ctx : Context) (env : FormulaEnvironment ctx) (extras : Extras)
    (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  Proofs.compileStepWith ctx env extras old current children

variable {ctx : Context} {env : FormulaEnvironment ctx} {extras : Extras}
    {old current : Goals} {children prior : List Appeal}

theorem compileStepWith_complete (env : FormulaEnvironment ctx)
    (source : sourceStepOk ctx extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStepWith ctx env extras old current children = some prior :=
  Proofs.compileStepWith_complete env source ordered checked

theorem compileStepWith_checked
    (compiled : compileStepWith ctx env extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true :=
  Proofs.compileStepWith_checked compiled

theorem compileStepWith_induction
    (compiled : compileStepWith ctx env extras old current children = some prior) :
    ∃ first rest claim lowered, old = first :: rest ∧ clauseFormula first = some claim ∧
      prior = .node .induction claim lowered (.induction extras.measure extras.cases) ::
        children.drop (premises claim extras).length ∧
      lowered.map Appeal.claim = premises claim extras ∧ Appeal.checkForest ctx lowered = true ∧
      Level1.Derives ctx claim :=
  Proofs.compileStepWith_induction compiled

/-- Every validated transition with checked children and the Milawa builder
requirements has a computed witness. -/
theorem compileStep_complete (builder : builderOk ctx = true)
    (source : sourceStepOk ctx extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStep ctx extras old current children = some prior :=
  Proofs.compileStep_complete builder source ordered checked

theorem compileStep_checked (compiled : compileStep ctx extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧ builderOk ctx = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true :=
  Proofs.compileStep_checked compiled

/-- The first result is a single Level 1 induction node, with each child
converted to its exact premise in source order. The remaining input appeals
are carried forward verbatim. -/
theorem compileStep_induction (compiled : compileStep ctx extras old current children = some prior) :
    ∃ first rest claim lowered, old = first :: rest ∧ clauseFormula first = some claim ∧
      prior = .node .induction claim lowered (.induction extras.measure extras.cases) ::
        children.drop (premises claim extras).length ∧
      lowered.map Appeal.claim = premises claim extras ∧ Appeal.checkForest ctx lowered = true ∧
      Level1.Derives ctx claim :=
  Proofs.compileStep_induction compiled

end Silmaril.Milawa.Level11.Induct
