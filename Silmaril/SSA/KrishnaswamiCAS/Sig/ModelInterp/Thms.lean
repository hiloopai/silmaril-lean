module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ModelInterp.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.Sig.ModelInterp

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ModelInterp.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Ref

variable {B : Type} (base : B → Type)

@[simp] theorem tyTo_tyOf : (A : Ty B) → (x : TyDen base A) → tyTo base A (tyOf base A x) = x :=
  proof_tyTo_tyOf base

@[simp] theorem tyOf_tyTo : (A : Ty B) → (x : A.interp base) → tyOf base A (tyTo base A x) = x :=
  proof_tyOf_tyTo base

theorem tyTo_injective (A : Ty B) : Function.Injective (tyTo base A) :=
  Function.LeftInverse.injective (tyOf_tyTo base A)

theorem tyOf_injective (A : Ty B) : Function.Injective (tyOf base A) :=
  Function.LeftInverse.injective (tyTo_tyOf base A)

end Ref

open Ref

section Env

universe w

variable {S : Sig} {K : IndexedElgotFreyd.{w} Type} (J : Interp S K)

@[simp] theorem Interp.envTo_envOf : (Γ : Ctx S) → (γ : EnvDen J.base Γ) →
    J.envTo Γ (J.envOf Γ γ) = γ :=
  Interp.proof_envTo_envOf J

@[simp] theorem Interp.envOf_envTo : (Γ : Ctx S) → (γ : J.ctx Γ) → J.envOf Γ (J.envTo Γ γ) = γ :=
  Interp.proof_envOf_envTo J

end Env

namespace Ref.ModelD16

universe w

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : ModelD16 𝔸 S W) {E : Type} {src trg : E → SSA.Ty S.Base}
  (K : IndexedElgotFreyd.{w} Type)

variable {K}

variable (eop : (f : S.EOp ⊕ E) → K.Hom ((Sum.elim S.esrc src f).interp I.base)
      ((Sum.elim S.etrg trg f).interp I.base))

/-- The two semantics of a variable agree. -/
theorem var_lift : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → (γ : (I.interpExt K eop).ctx Γ) →
    tyTo I.base A ((I.interpExt K eop).var x.lift γ) = I.var x ((I.interpExt K eop).envTo Γ γ) :=
  @proof_var_lift 𝔸 _ _ S W _ I E src trg K eop

/-- **The two semantics of a value agree** (bridge.md 2.2, (B2) for values): the map of the
categorical semantics, at an environment, is the value in the model. -/
theorem interpP_lift : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I.interpExt K eop).ctx Γ) →
    tyTo I.base A ((I.interpExt K eop).interpP v.lift γ) =
      I.val v ((I.interpExt K eop).envTo Γ γ) :=
  @proof_interpP_lift 𝔸 _ _ S W _ I E src trg K eop

/-- The same, from the side of the model. -/
theorem interpP_lift_envOf {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (I.interpExt K eop).interpP v.lift ((I.interpExt K eop).envOf Γ γ) =
      tyOf I.base A (I.val v γ) := by
  apply tyTo_injective I.base A
  rw [interpP_lift, tyTo_tyOf]
  exact congrArg (I.val v) ((I.interpExt K eop).envTo_envOf Γ γ)

end Ref.ModelD16

end SSA
