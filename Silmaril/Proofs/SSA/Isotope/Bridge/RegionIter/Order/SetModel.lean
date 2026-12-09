module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.SetModel.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Soundness.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.SetModel

/-! # Proofs: a strict native region refinement in the powerset model -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.SetModel

open CategoryTheory
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical.Ordered.SetModel

theorem exitInl_scoped' : exitInl.Scoped 1 0 := by
  simp [exitInl, LambdaSSA.Region.Scoped, LambdaSSA.Tm.Scoped]

theorem exitFlip_scoped' : exitFlip.Scoped 1 0 := by
  simp [exitFlip, LambdaSSA.Region.Scoped, LambdaSSA.Tm.Scoped]

theorem exitInl_typed' : LambdaSSA.Region.HasType ([] : List (Ty Empty)) exitInl (List.ofFn exits) :=
  .br rfl (.inl .unit)

theorem exitFlip_typed' : LambdaSSA.Region.HasType ([] : List (Ty Empty)) exitFlip (List.ofFn exits) :=
  .br rfl (.op .unit)

theorem exitInl_refinement_proof :
    LetIter.LocallyNameless.Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) flipRel .nil
      (encodeRegion exitInl exitInl_scoped') (encodeRegion exitFlip exitFlip_scoped')
      (SSA.FiniteSum.sumTy exits) :=
  .inl (.primitive ⟨rfl, rfl, rfl⟩ (.inl .unit) (.op .unit))

theorem exitInl_le_exitFlip_proof :
    denoteRegion JS MS exitInl_typed' ≤ denoteRegion JS MS exitFlip_typed' :=
  denoteRegion_le_of_refinement JS setLaws MS coinCoherent (fun _ _ => ⟨rfl, rfl⟩)
    (fun f hf => by cases f; cases hf) (fun h da db => flipRel_sound h da db)
    exitInl_scoped' exitFlip_scoped' (β := .nil) exitInl_typed' exitFlip_typed' exitInl_refinement_proof

theorem not_exitFlip_le_exitInl_proof :
    ¬ denoteRegion JS MS exitFlip_typed' ≤ denoteRegion JS MS exitInl_typed' := by
  have central : ∀ X : Type, PremonoidalCategory.IsCentral
      (JS.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := JS) X X).inv) := fun X =>
    LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso JS _ rfl rfl
  obtain ⟨d⟩ := encodeRegion_derivation (τ := Ty Empty) (β := .nil) exitInl_scoped' exitInl_typed'
  obtain ⟨d'⟩ := encodeRegion_derivation (τ := Ty Empty) (β := .nil) exitFlip_scoped' exitFlip_typed'
  exact fun h => exit_flip_not_le_proof d d' ((denoteRegion_le_iff_freeCodes JS MS setLaws.comp_mono central coinCoherent
    exitFlip_scoped' exitInl_scoped' (β := .nil) exitFlip_typed' exitInl_typed' d' d).1 h)

end Silmaril.Isotope.Morphism.SSAIter.SetModel
