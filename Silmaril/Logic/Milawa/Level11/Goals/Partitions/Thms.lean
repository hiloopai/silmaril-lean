module

public import Silmaril.Logic.Milawa.Level11.Goals.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.GoalPartitions

public section

namespace Silmaril.Milawa.Level11

theorem GoalVector.proofs_length {ctx : Context} {goals : Goals} (vector : GoalVector ctx goals) :
    vector.proofs.length = goals.length := by
  have exactGoals : goalFormulas goals = some (vector.proofs.map Level1.Appeal.claim) :=
    beq_iff_eq.mp vector.matchesGoals_eq
  simpa using Proofs.goalFormulas_length exactGoals

theorem checkForest_append (ctx : Context) (front back : List Level1.Appeal) :
    Level1.Appeal.checkForest ctx (front ++ back) =
      (Level1.Appeal.checkForest ctx front && Level1.Appeal.checkForest ctx back) :=
  Proofs.checkForest_append ctx front back

theorem join_matches {front back : Goals} {left right : List Level1.Appeal}
    (leftOk : matchesGoals front left = true) (rightOk : matchesGoals back right = true) :
    matchesGoals (front ++ back) (left ++ right) = true :=
  Proofs.join_matches leftOk rightOk

theorem split_matches {front back : Goals} {proofs : List Level1.Appeal}
    (matched : matchesGoals (front ++ back) proofs = true) :
    matchesGoals front (proofs.take front.length) = true ∧
      matchesGoals back (proofs.drop front.length) = true :=
  Proofs.split_matches matched

/-- Concatenate two independently checked segments in their original order. -/
@[expose] def GoalVector.append {ctx : Context} {front back : Goals}
    (left : GoalVector ctx front) (right : GoalVector ctx back) : GoalVector ctx (front ++ back) :=
  ⟨left.proofs ++ right.proofs, join_matches left.matchesGoals_eq right.matchesGoals_eq,
    by simp [checkForest_append, left.checked, right.checked]⟩

/-- Split at a goal boundary. Equal formulas in different roles keep their
original appeal positions. -/
@[expose] def GoalVector.split {ctx : Context} (front back : Goals)
    (vector : GoalVector ctx (front ++ back)) : GoalVector ctx front × GoalVector ctx back :=
  let matched := split_matches vector.matchesGoals_eq
  have forest : (Level1.Appeal.checkForest ctx (vector.proofs.take front.length) &&
      Level1.Appeal.checkForest ctx (vector.proofs.drop front.length)) = true := by
    rw [← checkForest_append, List.take_append_drop]
    exact vector.checked
  let checked := Bool.and_eq_true_iff.mp forest
  (⟨vector.proofs.take front.length, matched.1, checked.1⟩,
   ⟨vector.proofs.drop front.length, matched.2, checked.2⟩)

theorem GoalVector.split_proofs {ctx : Context} {front back : Goals}
    (vector : GoalVector ctx (front ++ back)) :
    (vector.split front back).1.proofs = vector.proofs.take front.length ∧
      (vector.split front back).2.proofs = vector.proofs.drop front.length :=
  ⟨rfl, rfl⟩

theorem GoalVector.split_join_proofs {ctx : Context} {front back : Goals}
    (vector : GoalVector ctx (front ++ back)) :
    (vector.split front back).1.proofs ++ (vector.split front back).2.proofs = vector.proofs :=
  List.take_append_drop _ _

end Silmaril.Milawa.Level11
