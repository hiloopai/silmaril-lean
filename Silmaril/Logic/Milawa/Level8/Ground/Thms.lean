module

public import Silmaril.Logic.Milawa.Level8.Ground.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.Ground.Compile

public section

namespace Silmaril.Milawa.Level8.Ground

/-- Every computed value has a checked PEQUAL appeal in the evaluator's context. -/
def Evaluation.appeal {ctx : Context} {term : Term} {value : Object}
    (evaluated : Evaluation ctx term value) (facts : ProofFacts ctx) : Level1.Appeal :=
  (Proofs.compile facts evaluated).val

theorem Evaluation.appeal_accepted {ctx : Context} {term : Term} {value : Object}
    (evaluated : Evaluation ctx term value) (facts : ProofFacts ctx) :
    Level1.level.Accepts ctx (evaluated.appeal facts) (.pequal term (.quote value)) :=
  (Proofs.compile facts evaluated).property

/-- Compile the exact target trace formula, including its hypbox and mode. -/
def Step.Result.appeal {ctx : Context} {step : Step} (result : step.Result ctx)
    (facts : ProofFacts ctx) : Level1.Appeal :=
  (Proofs.compileStep facts result).val

theorem Step.Result.appeal_accepted {ctx : Context} {step : Step} (result : step.Result ctx)
    (facts : ProofFacts ctx) : Level1.level.Accepts ctx (result.appeal facts) step.header.formula :=
  (Proofs.compileStep facts result).property

theorem Step.sourceGuard_fields (step : Step) (ctx : Context) :
    step.sourceGuard ctx = (step.header.atbl ctx &&
      recognizes ctx step.depth step.header.lhs step.header.rhs step.header.iffp) :=
  Proofs.sourceGuard_fields step ctx

theorem Step.sourceGuard_iff (step : Step) (ctx : Context) :
    step.sourceGuard ctx = true ↔
      step.header.atbl ctx = true ∧
        ∃ value, eval ctx step.depth step.header.lhs = some value ∧
          step.header.rhs = resultTerm step.header.iffp value :=
  Proofs.sourceGuard_iff step ctx

theorem proofFacts_of_guard {ctx : Context} (guard : proofFactsGuard ctx = true) : ProofFacts ctx :=
  Proofs.facts_of_guard guard

theorem ProofFacts.guard {ctx : Context} (facts : ProofFacts ctx) : proofFactsGuard ctx = true := by
  cases facts
  simp [proofFactsGuard, *]

def reduce (ctx : Context) (step : Step) : Option Level1.Appeal :=
  Proofs.reduce ctx step

/-- GROUND acceptance is decided by the source fields and context guards.
This refinement constructs the appeal after acceptance. -/
theorem reduce_accepted {ctx : Context} {step : Step} {goal : Formula}
    (accepted : level.Accepts ctx step goal) :
    ∃ appeal, reduce ctx step = some appeal ∧ Level1.level.Accepts ctx appeal goal :=
  Proofs.reduce_accepted accepted

def level_refines : level.Refines Level1.level :=
  ⟨reduce, reduce_accepted⟩

theorem level_contract : level.Contract :=
  level_refines.contract Level1.level_contract

end Silmaril.Milawa.Level8.Ground
