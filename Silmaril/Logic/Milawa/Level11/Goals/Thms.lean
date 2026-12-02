module

public import Silmaril.Logic.Milawa.Level11.Checked.Thms
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Goals

public section

namespace Silmaril.Milawa.Level11

theorem clauseFormula_arity {ctx : Context} {clause : Clause} {f : Formula}
    (terms : clause.all (termAt ctx) = true) (claim : clauseFormula clause = some f) :
    f.wellFormed ctx.hasArity = true :=
  Proofs.clauseFormula_arity terms claim

theorem GoalVector.check_complete {ctx : Context} {goals : Goals} {proofs : List Level1.Appeal}
    (matched : matchesGoals goals proofs = true)
    (checked : Level1.Appeal.checkForest ctx proofs = true) :
    ∃ v, GoalVector.check ctx goals proofs = some v ∧ v.proofs = proofs := by
  simp [GoalVector.check, matched, checked]

theorem CheckedAppeal.arity {ctx : Context} {claim : Formula}
    (proof : CheckedAppeal ctx claim) : claim.wellFormed ctx.hasArity = true :=
  Level1.derives_wellFormed (Level1.level_contract (Level1.accepts_iff.mpr
    ⟨proof.checked, proof.claim_eq⟩))

end Silmaril.Milawa.Level11
