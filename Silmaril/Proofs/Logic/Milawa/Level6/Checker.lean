module

public import Silmaril.Logic.Milawa.Level6.Defs
import Silmaril.Logic.Milawa.Level6.Context.Thms
import Silmaril.Logic.Milawa.ClauseRules.Thms
import Silmaril.Proofs.Logic.Milawa.Level6.Split

public section

namespace Silmaril.Milawa.Level6.Proofs

open ClauseRules

universe u
variable {Prior : Type u} {prior : PriorStep Prior} {ctx : Context}

theorem stepDerives (inherited : prior.Sound) (ready : SourceContext ctx) {method : Level1.Method}
    {claim : Formula} {children : List Formula} {extras : Extras Prior}
    (accepted : step prior ctx method claim children extras = true)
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
    exact inherited ready accepted proofs

mutual
  private theorem checkTreeDerives (inherited : prior.Sound) (ready : SourceContext ctx)
      (appeal : Appeal Prior) (h : checkTree prior ctx appeal = true) :
      Level1.Derives ctx appeal.claim := by
    cases appeal with
    | node method claim children extras =>
      have both := Bool.and_eq_true_iff.mp h
      exact stepDerives inherited ready both.1
        (checkForestDerives inherited ready children both.2)

  private theorem checkForestDerives (inherited : prior.Sound) (ready : SourceContext ctx)
      (appeals : List (Appeal Prior)) (h : checkForest prior ctx appeals = true) :
      ∀ f ∈ appeals.map Appeal.claim, Level1.Derives ctx f := by
    cases appeals with
    | nil => simp
    | cons appeal rest =>
      intro f m
      have both := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.1 m with rfl | m
      · exact checkTreeDerives inherited ready appeal both.1
      · exact checkForestDerives inherited ready rest both.2 f m
end

theorem levelContract (inherited : prior.Sound) : (level prior).Contract := by
  intro ctx appeal claim accepted
  change (if checkContext ctx && checkTree prior ctx appeal then some appeal.claim else none) =
    some claim at accepted
  split at accepted
  · rename_i both
    have gate := Bool.and_eq_true_iff.mp both
    cases accepted
    exact checkTreeDerives inherited ((checkContext_iff _).1 gate.1) appeal gate.2
  · contradiction

end Silmaril.Milawa.Level6.Proofs
