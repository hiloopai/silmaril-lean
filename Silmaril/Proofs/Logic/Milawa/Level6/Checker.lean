module

public import Silmaril.Logic.Milawa.Level6.Defs
import Silmaril.Logic.Milawa.Level6.Context.Thms
import Silmaril.Logic.Milawa.Level5.Thms
import Silmaril.Logic.Milawa.ClauseRules.Thms
import Silmaril.Proofs.Logic.Milawa.Level6.Split

public section

namespace Silmaril.Milawa.Level6.Proofs

open ClauseRules

variable {ctx : Context}

theorem stepDerives (ready : SourceContext ctx) {method : Level1.Method}
    {claim : Formula} {children : List Formula} {extras : Extras}
    (accepted : step ctx method claim children extras = true)
    (proofs : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  unfold step at accepted
  split at accepted
  · cases extras <;> try contradiction
    exact simpleSplitDerives ready accepted proofs
  · cases extras <;> try contradiction
    exact simpleLimsplitDerives ready accepted proofs
  · cases extras <;> try contradiction
    exact factorCheck_derives ready.factorBasis ready.arities accepted
  · cases extras <;> try contradiction
    exact Level5.step_derives ready.toLevel5 accepted proofs

mutual
  theorem checkTreeDerives (ready : SourceContext ctx)
      (appeal : Appeal) (h : checkTree ctx appeal = true) :
      Level1.Derives ctx appeal.claim := by
    cases appeal with
    | node method claim children extras =>
      have both := Bool.and_eq_true_iff.mp h
      exact stepDerives ready both.1
        (checkForestDerives ready children both.2)

  theorem checkForestDerives (ready : SourceContext ctx)
      (appeals : List Appeal) (h : checkForest ctx appeals = true) :
      ∀ f ∈ appeals.map Appeal.claim, Level1.Derives ctx f := by
    cases appeals with
    | nil => simp
    | cons appeal rest =>
      intro f m
      have both := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.1 m with rfl | m
      · exact checkTreeDerives ready appeal both.1
      · exact checkForestDerives ready rest both.2 f m
end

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

theorem levelContract : level.Contract := by
  intro ctx appeal claim accepted
  obtain ⟨ready, checked, rfl⟩ := acceptsIff.1 accepted
  exact checkTreeDerives ready appeal checked

end Silmaril.Milawa.Level6.Proofs
