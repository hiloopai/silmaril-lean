module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Defs
import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Thms
import Silmaril.Proofs.Logic.Milawa.Level7.Split

public section

namespace Silmaril.Milawa.ClauseRules.Level7.Proofs

variable {ctx : Context}

theorem proofpIff {appeal : Appeal} :
    proofp ctx appeal = true ↔ SourceContext ctx ∧ checkTree ctx appeal = true := by
  simp [proofp, checkContext_iff]

theorem acceptsIff {appeal : Appeal} {claim : Formula} :
    level.Accepts ctx appeal claim ↔
      SourceContext ctx ∧ checkTree ctx appeal = true ∧ appeal.claim = claim := by
  change (if proofp ctx appeal then some appeal.claim else none) = some claim ↔ _
  by_cases accepted : proofp ctx appeal = true
  · simp [accepted, (proofpIff.1 accepted).1, (proofpIff.1 accepted).2]
  · simp [accepted, ← and_assoc, mt proofpIff.2 accepted]

mutual
  theorem checkTreeDerives (ready : SourceContext ctx)
      (appeal : Appeal) (accepted : checkTree ctx appeal = true) :
      Level1.Derives ctx appeal.claim := by
    cases appeal with
    | node method claim children extras =>
      have both := Bool.and_eq_true_iff.mp accepted
      exact stepDerives ready.toLevel6 both.1
        (checkForestDerives ready children both.2)

  theorem checkForestDerives (ready : SourceContext ctx)
      (appeals : List Appeal) (accepted : checkForest ctx appeals = true) :
      ∀ f ∈ appeals.map Appeal.claim, Level1.Derives ctx f := by
    cases appeals with
    | nil => simp
    | cons appeal rest =>
      intro f member
      have both := Bool.and_eq_true_iff.mp accepted
      rcases List.mem_cons.1 member with rfl | m
      · exact checkTreeDerives ready appeal both.1
      · exact checkForestDerives ready rest both.2 f m
end

theorem levelContract : level.Contract := by
  intro ctx appeal claim accepted
  obtain ⟨ready, checked, rfl⟩ := acceptsIff.1 accepted
  exact checkTreeDerives ready appeal checked

end Silmaril.Milawa.ClauseRules.Level7.Proofs
