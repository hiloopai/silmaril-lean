module

public import Silmaril.Logic.Milawa.Level11.Defs
import Silmaril.Proofs.Logic.Milawa.Level11

public section

namespace Silmaril.Milawa.Level11

universe u v

variable {Formula : Type u} {Proof : Formula → Type v} [DecidableEq Formula]

theorem matchesAppeal_iff (history : GoalHistory Formula) (conclusion : Formula)
    (children : List Formula) : history.matchesAppeal conclusion children = true ↔
      conclusion ∈ history.original ∧ children = history.current := by
  simp [GoalHistory.matchesAppeal]

theorem reuseWorldGoals_isSome (history : GoalHistory Formula)
    (proofs : ProofList Proof history.current) :
    (history.reuseWorldGoals proofs).isSome = history.worldOnly :=
  Proofs.reuseWorldGoals_isSome history proofs

theorem reuseWorldConclusion_isSome (history : GoalHistory Formula) (claim : Formula)
    (proofs : ProofList Proof history.current) :
    (history.reuseWorldConclusion claim proofs).isSome = true ↔
      history.worldOnly = true ∧ claim ∈ history.original :=
  Proofs.reuseWorldConclusion_isSome history claim proofs

end Silmaril.Milawa.Level11
