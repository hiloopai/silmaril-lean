module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.SetModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Example.Thms

/-! # Proofs: the coin regions in the locally small ordered class -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.SetModel.CompleteExample

open CategoryTheory
open SSA.FiniteSum (sumTy)
open LetIter.Semantics.Categorical.Ordered.SetModel
open LetIter.Semantics.Categorical.Syntactic (repairedTheory)
open LetIter.Semantics.Categorical.Syntactic.OrderedExample (flipRel_substClosed)

theorem exitInl_valid_proof :
    OrderedRegionValidity false flipRel (β := .nil) exitInl_typed exitFlip_typed :=
  (compiledRefinement_iff_orderedRegionValidity false flipRel_substClosed exitInl_scoped exitFlip_scoped
    (β := .nil) exitInl_typed exitFlip_typed).1 (exitInl_refinement.monotone fun h => Or.inl h)

theorem exitFlip_not_compiledRefinement_proof :
    ¬ LetIter.LocallyNameless.Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) (repairedTheory flipRel) .nil
        (encodeRegion exitFlip exitFlip_scoped) (encodeRegion exitInl exitInl_scoped) (sumTy exits) := by
  intro h
  have v : OrderedRegionValidity false flipRel (β := .nil) exitFlip_typed exitInl_typed :=
    (compiledRefinement_iff_orderedRegionValidity false flipRel_substClosed exitFlip_scoped exitInl_scoped
      (β := .nil) exitFlip_typed exitInl_typed).1 h
  exact not_exitFlip_le_exitInl (v JS MS setHomPreorder setLaws coinCoherent
    (fun _ _ => ⟨rfl, rfl⟩) (fun f hf => by cases f; cases hf)
    (fun h dx dy => flipRel_sound h dx dy))

end Silmaril.Isotope.Morphism.SSAIter.SetModel.CompleteExample
