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

/-- Split at the number of goals and preserve the corresponding appeals. -/
def GoalVector.partition {ctx : Context} {left right : Goals} (vector : GoalVector ctx (left ++ right)) :
    GoalVector ctx left × GoalVector ctx right :=
  let ordered := Proofs.matchedSplit vector.matchesGoals_eq
  ⟨⟨vector.proofs.take left.length, ordered.1, Proofs.checkedTake vector.checked left.length⟩,
    ⟨vector.proofs.drop left.length, ordered.2, Proofs.checkedDrop vector.checked left.length⟩⟩

theorem GoalVector.partition_take {ctx : Context} {left right : Goals}
    (vector : GoalVector ctx (left ++ right)) :
    vector.partition.1.proofs = vector.proofs.take left.length := by unfold partition; rfl

theorem GoalVector.partition_drop {ctx : Context} {left right : Goals}
    (vector : GoalVector ctx (left ++ right)) :
    vector.partition.2.proofs = vector.proofs.drop left.length := by unfold partition; rfl

def GoalVector.singleProof {ctx : Context} {clause : Clause} {f : Formula}
    (claim : clauseFormula clause = some f) (vector : GoalVector ctx [clause]) : CheckedAppeal ctx f :=
  (vector.pop claim).1

end Silmaril.Milawa.Level11
