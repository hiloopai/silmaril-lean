module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.SetModel.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Soundness.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Order.SetModel

/-! # A strict native region refinement in the powerset model

In Kleisli `SetM` with the coin signature (`flip ()` returns both tags):

- `exitInl_refinement`: the compiled programs satisfy the LetIter syntactic
  refinement `encodeRegion exitInl ⊑ encodeRegion exitFlip`. It is the `inl`
  congruence applied to the primitive `flipRel` step.
- `exitInl_le_exitFlip`: hence the native regions satisfy
  `denoteRegion exitInl ≤ denoteRegion exitFlip`, by
  `denoteRegion_le_of_refinement` with the model evidence `setLaws`,
  `coinCoherent` and `flipRel_sound`.
- `not_exitFlip_le_exitInl`: the reverse native inequality fails, so the
  refinement is strict.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.SetModel

open CategoryTheory
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical.Ordered.SetModel

theorem exitInl_scoped : exitInl.Scoped 1 0 := by
  simp [exitInl, LambdaSSA.Region.Scoped, LambdaSSA.Tm.Scoped]

theorem exitFlip_scoped : exitFlip.Scoped 1 0 := by
  simp [exitFlip, LambdaSSA.Region.Scoped, LambdaSSA.Tm.Scoped]

theorem exitInl_typed : LambdaSSA.Region.HasType ([] : List (Ty Empty)) exitInl (List.ofFn exits) :=
  .br rfl (.inl .unit)

theorem exitFlip_typed : LambdaSSA.Region.HasType ([] : List (Ty Empty)) exitFlip (List.ofFn exits) :=
  .br rfl (.op .unit)

theorem encodeRegion_exitInl : encodeRegion exitInl exitInl_scoped = .inl (.inl .unit) := rfl

theorem encodeRegion_exitFlip : encodeRegion exitFlip exitFlip_scoped = .inl (.op .flip .unit) := rfl

theorem exitInl_refinement :
    LetIter.LocallyNameless.Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) flipRel .nil
      (encodeRegion exitInl exitInl_scoped) (encodeRegion exitFlip exitFlip_scoped)
      (SSA.FiniteSum.sumTy exits) :=
  exitInl_refinement_proof

theorem exitInl_le_exitFlip :
    denoteRegion JS MS exitInl_typed ≤ denoteRegion JS MS exitFlip_typed :=
  exitInl_le_exitFlip_proof

theorem not_exitFlip_le_exitInl :
    ¬ denoteRegion JS MS exitFlip_typed ≤ denoteRegion JS MS exitInl_typed :=
  not_exitFlip_le_exitInl_proof

end Silmaril.Isotope.Morphism.SSAIter.SetModel
