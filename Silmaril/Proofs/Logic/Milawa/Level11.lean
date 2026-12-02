module

public import Silmaril.Logic.Milawa.Level11.Defs
public import Silmaril.Logic.Milawa.RulePremises.Thms

public section

namespace Silmaril.Milawa.Level11.Proofs

universe u v

variable {Formula : Type u} {Proof : Formula → Type v} [DecidableEq Formula]

theorem reuseWorldGoals_isSome (history : GoalHistory Formula)
    (proofs : ProofList Proof history.current) :
    (history.reuseWorldGoals proofs).isSome = history.worldOnly := by
  induction history with
  | initial goals => rfl
  | step name goals history ih =>
    by_cases h : name ∈ worldTactics
    · by_cases same : goals = history.current
      · simp [GoalHistory.reuseWorldGoals, GoalHistory.worldOnly, h, same]
        exact ih _
      · simp [GoalHistory.reuseWorldGoals, GoalHistory.worldOnly, h, same]
    · simp [GoalHistory.reuseWorldGoals, GoalHistory.worldOnly, h]

theorem reuseWorldConclusion_isSome (history : GoalHistory Formula) (claim : Formula)
    (proofs : ProofList Proof history.current) :
    (history.reuseWorldConclusion claim proofs).isSome = true ↔
      history.worldOnly = true ∧ claim ∈ history.original := by
  have existsProofs := reuseWorldGoals_isSome history proofs
  cases h : history.reuseWorldGoals proofs with
  | none =>
    simp [h] at existsProofs
    simp [GoalHistory.reuseWorldConclusion, h, existsProofs]
  | some witnesses =>
    simp [h] at existsProofs
    simp [GoalHistory.reuseWorldConclusion, h, existsProofs, ProofList.find_isSome]

end Silmaril.Milawa.Level11.Proofs
