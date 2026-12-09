module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Separation.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.CategoryLocallySmallValidity

/-! # Completeness of repaired refinement in the locally small ordered class

`Ordered.OrderedLocallySmallValidity` (#7902) is ordered validity in the
existing locally small coherent class of `RepairedLocallySmallValidity`:
`Type 1` objects, small homs, central unit, typing coherence, shared tensor
comparisons, pure primitive interpretations. Each model carries a chosen hom
preorder with `Ordered.Laws` in which the primitive refinements hold. The
Kleisli `SetM` model of #7862 belongs to this class.

`refinement_iff_orderedLocallySmallValidity`: for primitive theories closed
under pure typed substitution, refinement over `R` and `AbortSequence` is
exactly ordered validity in this class.

- Soundness is `Ordered.orderedValidity_of_refinement` (#7902).
- Completeness lifts the separating model of
  `refinement_iff_repairedOrderedValidity` along the existing `ULift` model lift
  of `abortEquiv_iff_repairedLocallySmallValidity`. The lift has the same homs,
  so the refinement order is read directly on it (`liftOrder`).
  - Composition and left whiskering are unchanged.
  - Copairing and iteration differ by the coproduct comparison, so they stay
    monotone (`liftLaws`).
  - Denotations differ by an isomorphic context comparison, so their order is
    preserved and reflected (`denote_le_iff_lift`). This covers primitive
    satisfaction as well.

The model class is unchanged. Theories not closed under substitution are not
covered.
-/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic

open Silmaril.Isotope.LetIter.LocallyNameless (Derivation Refinement TypedRelation Tm)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {R : TypedRelation Empty Φ τ}

/-- **Soundness and completeness** of repaired refinement in the locally small
ordered class, for substitution-closed primitive theories. -/
theorem refinement_iff_orderedLocallySmallValidity (hR : SubstClosed pe R) {n : Nat}
    {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ (Ctx.nil : Ctx Empty τ) β a A)
    (db : Derivation Φ (Ctx.nil : Ctx Empty τ) β b A) :
    Refinement pe (Ctx.nil : Ctx Empty τ) (repairedTheory R) β a b A ↔
      Ordered.OrderedLocallySmallValidity pe R da db :=
  ⟨fun h => Ordered.orderedValidity_of_refinement pe h da db,
    LocallySmallValidityProofs.orderedLocallySmall_complete pe hR da db⟩

end Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic
