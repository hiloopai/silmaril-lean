module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Order.Complete

/-! # Native region inequalities are exactly compiled repaired refinements

`compiledRefinement_iff_orderedRegionValidity`: let `r`, `r'` be exactly typed
native λSSA regions (full syntax, nested CFGs included) over free type codes,
with the same bound context and ordered exit family. Let `R` be a primitive
refinement theory on LetIter terms that is closed under pure typed
substitution. Then the following are equivalent:

- the compiled programs `encodeRegion r` and `encodeRegion r'` are related by
  LetIter `Refinement` over `R` and `AbortSequence`;
- `denoteRegion r ≤ denoteRegion r'` in every model of the locally small
  ordered class in which `R` holds (`OrderedRegionValidity`).

This composes `refinement_iff_orderedLocallySmallValidity` with #7827's
`denoteRegion_le_iff_freeCodes`. The central diagonals it needs come from the
class's shared tensor comparisons.

The syntactic side is refinement of the compiled programs. It is not an
independent rewrite system on native regions, and `R` constrains LetIter
terms, not native regions.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter

open SSA.FiniteSum (sumTy)
open LetIter.Semantics.Categorical.Syntactic (SubstClosed repairedTheory)

/-- **Soundness and completeness** of compiled repaired refinement for native
region inequalities in the locally small ordered class. -/
theorem compiledRefinement_iff_orderedRegionValidity {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]
    (pe : ε) {R : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α)} (hR : SubstClosed pe R)
    {r r' : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) (hs' : r'.Scoped labels n)
    {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)) :
    LetIter.LocallyNameless.Refinement pe (Ctx.nil : Ctx Empty (Ty α)) (repairedTheory R) β
        (encodeRegion r hs) (encodeRegion r' hs') (sumTy L) ↔
      OrderedRegionValidity pe R hr hr' :=
  CompleteProofs.compiledRefinement_iff pe hR hs hs' hr hr'

end Silmaril.Isotope.Morphism.SSAIter
