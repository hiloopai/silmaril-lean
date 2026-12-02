module

public import Silmaril.Logic.Milawa.Level11.Goals.Thms

public section

namespace Silmaril.Milawa.Level11.Proofs

theorem goalFormulas_length {goals : Goals} {formulas : List Formula}
    (exactGoals : goalFormulas goals = some formulas) : formulas.length = goals.length := by
  induction goals generalizing formulas with
  | nil => cases exactGoals; rfl
  | cons clause rest ih =>
    cases head : clauseFormula clause <;> cases tail : goalFormulas rest <;>
      simp [goalFormulas, List.mapM_cons, head,
        show List.mapM clauseFormula rest = _ from tail] at exactGoals
    subst formulas
    simp [ih tail]

theorem checkForest_append (ctx : Context) (front back : List Level1.Appeal) :
    Level1.Appeal.checkForest ctx (front ++ back) =
      (Level1.Appeal.checkForest ctx front && Level1.Appeal.checkForest ctx back) := by
  induction front with
  | nil => rfl
  | cons first rest ih => simp [Level1.Appeal.checkForest, ih, Bool.and_assoc]

theorem join_matches {front back : Goals} {left right : List Level1.Appeal}
    (leftOk : matchesGoals front left = true) (rightOk : matchesGoals back right = true) :
    matchesGoals (front ++ back) (left ++ right) = true := by
  have hl : List.mapM clauseFormula front = some (left.map Level1.Appeal.claim) :=
    beq_iff_eq.mp leftOk
  have hr : List.mapM clauseFormula back = some (right.map Level1.Appeal.claim) :=
    beq_iff_eq.mp rightOk
  simp [matchesGoals, goalFormulas, List.mapM_append, hl, hr]

theorem split_matches {front back : Goals} {proofs : List Level1.Appeal}
    (matched : matchesGoals (front ++ back) proofs = true) :
    matchesGoals front (proofs.take front.length) = true ∧
      matchesGoals back (proofs.drop front.length) = true := by
  have exactGoals := beq_iff_eq.mp matched
  cases leftEq : goalFormulas front <;> cases rightEq : goalFormulas back <;>
    simp [goalFormulas, List.mapM_append,
      show List.mapM clauseFormula front = _ from leftEq,
      show List.mapM clauseFormula back = _ from rightEq] at exactGoals
  have lengthEq := goalFormulas_length leftEq
  constructor
  · apply beq_iff_eq.mpr
    rw [leftEq, List.map_take, ← exactGoals, ← lengthEq, List.take_left]
  · apply beq_iff_eq.mpr
    rw [rightEq, List.map_drop, ← exactGoals, ← lengthEq, List.drop_left]

end Silmaril.Milawa.Level11.Proofs
