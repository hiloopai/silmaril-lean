module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ModelInterp.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ModelInterp.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Ref

variable {B : Type} (base : B → Type)

@[local simp] theorem proof_tyTo_tyOf : (A : Ty B) → (x : TyDen base A) → tyTo base A (tyOf base A x) = x
  | .base _, _ => rfl
  | .unit, _ => rfl
  | .prod A B, x => Prod.ext (proof_tyTo_tyOf A x.1) (proof_tyTo_tyOf B x.2)
  | .zero, _ => rfl
  | .sum A B, x => by
      rcases x with a | b
      · exact congrArg Sum.inl (proof_tyTo_tyOf A a)
      · exact congrArg Sum.inr (proof_tyTo_tyOf B b)

@[local simp] theorem proof_tyOf_tyTo : (A : Ty B) → (x : A.interp base) → tyOf base A (tyTo base A x) = x
  | .base _, _ => rfl
  | .unit, _ => rfl
  | .prod A B, x => Prod.ext (proof_tyOf_tyTo A x.1) (proof_tyOf_tyTo B x.2)
  | .zero, _ => rfl
  | .sum A B, x => by
      rcases x with a | b
      · exact congrArg Sum.inl (proof_tyOf_tyTo A a)
      · exact congrArg Sum.inr (proof_tyOf_tyTo B b)

end Ref

open Ref

section Env

universe w

variable {S : Sig} {K : IndexedElgotFreyd.{w} Type} (J : Interp S K)

@[local simp] theorem Interp.proof_envTo_envOf : (Γ : Ctx S) → (γ : EnvDen J.base Γ) →
    J.envTo Γ (J.envOf Γ γ) = γ
  | [], _ => rfl
  | A :: Γ, γ => Prod.ext (Interp.proof_envTo_envOf Γ γ.1) (proof_tyTo_tyOf J.base A γ.2)

@[local simp] theorem Interp.proof_envOf_envTo : (Γ : Ctx S) → (γ : J.ctx Γ) → J.envOf Γ (J.envTo Γ γ) = γ
  | [], _ => rfl
  | A :: Γ, γ => Prod.ext (Interp.proof_envOf_envTo Γ γ.1) (proof_tyOf_tyTo J.base A γ.2)

end Env

namespace Ref.ModelD16

universe w

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : ModelD16 𝔸 S W) {E : Type} {src trg : E → SSA.Ty S.Base}
  (K : IndexedElgotFreyd.{w} Type)

variable {K}

variable (eop : (f : S.EOp ⊕ E) → K.Hom ((Sum.elim S.esrc src f).interp I.base)
      ((Sum.elim S.etrg trg f).interp I.base))

theorem proof_var_lift : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → (γ : (I.interpExt K eop).ctx Γ) →
    tyTo I.base A ((I.interpExt K eop).var x.lift γ) = I.var x ((I.interpExt K eop).envTo Γ γ)
  | _ :: _, _, .z, _ => rfl
  | _ :: _, _, .s x, γ => proof_var_lift x γ.1

theorem proof_interpP_lift : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I.interpExt K eop).ctx Γ) →
    tyTo I.base A ((I.interpExt K eop).interpP v.lift γ) =
      I.val v ((I.interpExt K eop).envTo Γ γ)
  | _, _, .var x, γ => by
      simp only [Tm.lift, Interp.interpP, val]
      exact I.proof_var_lift eop x γ
  | _, _, .pop p v, γ => by
      simp only [Tm.lift, Interp.interpP, val]
      rw [← proof_interpP_lift v γ]
      exact proof_tyTo_tyOf I.base _ _
  | _, _, .let_ v w, γ => by
      simp only [Tm.lift, Interp.interpP, val]
      rw [← proof_interpP_lift v γ]
      exact proof_interpP_lift w (γ, (I.interpExt K eop).interpP v.lift γ)
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, γ => by
      simp only [Tm.lift, Interp.interpP, val]
      exact Prod.ext (proof_interpP_lift v γ) (proof_interpP_lift w γ)
  | _, _, .letpair v w, γ => by
      simp only [Tm.lift, Interp.interpP, val]
      rw [← proof_interpP_lift v γ]
      exact proof_interpP_lift w ((γ, ((I.interpExt K eop).interpP v.lift γ).1),
        ((I.interpExt K eop).interpP v.lift γ).2)
  | _, _, .inl v, γ => by
      simp only [Tm.lift, Interp.interpP, val]
      exact congrArg Sum.inl (proof_interpP_lift v γ)
  | _, _, .inr v, γ => by
      simp only [Tm.lift, Interp.interpP, val]
      exact congrArg Sum.inr (proof_interpP_lift v γ)
  | _, _, .case v w₁ w₂, γ => by
      simp only [Tm.lift, Interp.interpP, val]
      rw [← proof_interpP_lift v γ]
      show tyTo I.base _ (Sum.elim _ _ ((I.interpExt K eop).interpP v.lift γ)) = _
      rcases (I.interpExt K eop).interpP v.lift γ with a | b
      · exact proof_interpP_lift w₁ (γ, a)
      · exact proof_interpP_lift w₂ (γ, b)
  | _, _, .abort v, γ => ((I.interpExt K eop).interpP v.lift γ : PEmpty).elim

end Ref.ModelD16

end SSA
