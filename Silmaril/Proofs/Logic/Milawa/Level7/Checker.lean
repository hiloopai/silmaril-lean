module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Defs
import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Thms
import Silmaril.Proofs.Logic.Milawa.Level7.Split

public section

namespace Silmaril.Milawa.ClauseRules.Level7.Proofs

universe u

variable {Prior : Type u} {prior : Level6.PriorStep Prior} {ctx : Context}

theorem proofpIff {appeal : Appeal Prior} :
    proofp prior ctx appeal = true ↔ SourceContext ctx ∧ checkTree prior ctx appeal = true := by
  simp [proofp, checkContext_iff]

theorem acceptsIff {appeal : Appeal Prior} {claim : Formula} :
    (level prior).Accepts ctx appeal claim ↔
      SourceContext ctx ∧ checkTree prior ctx appeal = true ∧ appeal.claim = claim := by
  change (if proofp prior ctx appeal then some appeal.claim else none) = some claim ↔ _
  by_cases accepted : proofp prior ctx appeal = true
  · simp [accepted, (proofpIff.1 accepted).1, (proofpIff.1 accepted).2]
  · simp [accepted, ← and_assoc, mt proofpIff.2 accepted]

mutual
  theorem checkTreeDerives (inherited : prior.Sound) (ready : SourceContext ctx)
      (appeal : Appeal Prior) (accepted : checkTree prior ctx appeal = true) :
      Level1.Derives ctx appeal.claim := by
    cases appeal with
    | node method claim children extras =>
      have both := Bool.and_eq_true_iff.mp accepted
      exact stepDerives inherited ready.toLevel6 both.1
        (checkForestDerives inherited ready children both.2)

  theorem checkForestDerives (inherited : prior.Sound) (ready : SourceContext ctx)
      (appeals : List (Appeal Prior)) (accepted : checkForest prior ctx appeals = true) :
      ∀ f ∈ appeals.map Appeal.claim, Level1.Derives ctx f := by
    cases appeals with
    | nil => simp
    | cons appeal rest =>
      intro f member
      have both := Bool.and_eq_true_iff.mp accepted
      rcases List.mem_cons.1 member with rfl | m
      · exact checkTreeDerives inherited ready appeal both.1
      · exact checkForestDerives inherited ready rest both.2 f m
end

theorem levelContract (inherited : prior.Sound) : (level prior).Contract := by
  intro ctx appeal claim accepted
  obtain ⟨ready, checked, rfl⟩ := acceptsIff.1 accepted
  exact checkTreeDerives inherited ready appeal checked

end Silmaril.Milawa.ClauseRules.Level7.Proofs
