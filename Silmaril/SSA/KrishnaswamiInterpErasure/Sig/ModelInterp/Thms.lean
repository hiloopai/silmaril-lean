module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Sig.ModelInterp.Defs
import Silmaril.Proofs.SSA.KrishnaswamiInterpErasure.Sig.ModelInterp

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ModelInterp.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open Ref

namespace Ref.Interpretation

universe w

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  (I : Interpretation 𝔸 𝒟 W) {E : Type} {src trg : E → SSA.Ty S.Base}
  (K : IndexedElgotFreyd.{w} Type)

variable {K}

variable (eop : (f : S.EOp ⊕ E) → K.Hom ((Sum.elim S.esrc src f).interp I.base)
      ((Sum.elim S.etrg trg f).interp I.base))

/-- **The two semantics of a value agree** (bridge.md 2.2, (B2) for values): the map of the
categorical semantics, at an environment, is the value in the model. -/
theorem interpP_lift : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I.interpExt K eop).ctx Γ) →
    tyTo I.base A ((I.interpExt K eop).interpP v.lift γ) =
      I.val v ((I.interpExt K eop).envTo Γ γ) :=
  @proof_interpP_lift 𝔸 _ _ S 𝒟 W _ I E src trg K eop

/-- The same, from the side of the model. -/
theorem interpP_lift_envOf {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (I.interpExt K eop).interpP v.lift ((I.interpExt K eop).envOf Γ γ) =
      tyOf I.base A (I.val v γ) := by
  apply tyTo_injective I.base A
  rw [interpP_lift, tyTo_tyOf]
  exact congrArg (I.val v) ((I.interpExt K eop).envTo_envOf Γ γ)

end Ref.Interpretation

end SSA.Designated
