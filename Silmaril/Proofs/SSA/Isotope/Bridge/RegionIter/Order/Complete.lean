module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.LocallySmall.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Proofs: native region inequalities and compiled refinement -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.CompleteProofs

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open SSA.FiniteSum (sumTy)
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical.Syntactic (SubstClosed repairedTheory)

theorem compiledRefinement_iff {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)
    {R : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α)} (hR : SubstClosed pe R)
    {r r' : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) (hs' : r'.Scoped labels n)
    {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)) :
    LetIter.LocallyNameless.Refinement pe (Ctx.nil : Ctx Empty (Ty α)) (repairedTheory R) β
        (encodeRegion r hs) (encodeRegion r' hs') (sumTy L) ↔
      OrderedRegionValidity pe R hr hr' := by
  obtain ⟨d⟩ := encodeRegion_derivation (τ := Ty α) (β := β) hs hr
  obtain ⟨d'⟩ := encodeRegion_derivation (τ := Ty α) (β := β) hs' hr'
  rw [LetIter.Semantics.Categorical.Syntactic.refinement_iff_orderedLocallySmallValidity pe hR d d']
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure hRm
    let _ := ord
    have central : ∀ X : V, PremonoidalCategory.IsCentral
        (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
          (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv) := fun X => by
      obtain ⟨e, he⟩ := shared X X
      exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
    exact (denoteRegion_le_iff_freeCodes J M laws.comp_mono central coh hs hs' hr hr' d d').2
      (h J M ord laws coh shared pure hRm)
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure hRm
    let _ := ord
    have central : ∀ X : V, PremonoidalCategory.IsCentral
        (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
          (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv) := fun X => by
      obtain ⟨e, he⟩ := shared X X
      exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
    exact (denoteRegion_le_iff_freeCodes J M laws.comp_mono central coh hs hs' hr hr' d d').1
      (h J M ord laws coh shared pure hRm)

end Silmaril.Isotope.Morphism.SSAIter.CompleteProofs
