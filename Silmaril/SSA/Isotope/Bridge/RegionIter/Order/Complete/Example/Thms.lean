module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.SetModel.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Order.Complete.Example

/-! # Regression: the coin regions in the locally small ordered class

For the coin theory `flipRel` (closed under substitution) and the native
regions `exitInl = br 0 (inl ())` and `exitFlip = br 0 (flip ())` of #7862:

- `exitInl_valid`: `denoteRegion exitInl ≤ denoteRegion exitFlip` in every
  model of the locally small ordered class satisfying `flipRel`. It is
  obtained from the compiled refinement of #7862 through
  `compiledRefinement_iff_orderedRegionValidity`.
- `exitFlip_not_compiledRefinement`: the compiled programs are not related
  in the other direction. A compiled refinement would be valid in the class,
  but the Kleisli `SetM` coin model is in the class and refutes it
  (`not_exitFlip_le_exitInl`).
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.SetModel.CompleteExample

open SSA.FiniteSum (sumTy)
open LetIter.Semantics.Categorical.Ordered.SetModel
open LetIter.Semantics.Categorical.Syntactic (repairedTheory)

theorem exitInl_valid : OrderedRegionValidity false flipRel (β := .nil) exitInl_typed exitFlip_typed :=
  exitInl_valid_proof

theorem exitFlip_not_compiledRefinement :
    ¬ LetIter.LocallyNameless.Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) (repairedTheory flipRel) .nil
        (encodeRegion exitFlip exitFlip_scoped) (encodeRegion exitInl exitInl_scoped) (sumTy exits) :=
  exitFlip_not_compiledRefinement_proof

end Silmaril.Isotope.Morphism.SSAIter.SetModel.CompleteExample
