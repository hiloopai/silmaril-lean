module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ModelInterp.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ModelInterp.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open Ref

namespace Ref.Model

universe w

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  (I : Model 𝔸 𝒟 W) {E : Type} {src trg : E → SSA.Ty S.Base}
  (K : IndexedElgotFreyd.{w} Type)

variable {K}

variable (eop : (f : S.EOp ⊕ E) → K.Hom ((Sum.elim S.esrc src f).interp I.base)
      ((Sum.elim S.etrg trg f).interp I.base))

theorem proof_interpP_lift : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I.interpExt K eop).ctx Γ) →
    tyTo I.base A ((I.interpExt K eop).interpP v.lift γ) =
      I.val v ((I.interpExt K eop).envTo Γ γ)
  | _, _, .var x, γ => by
      simp only [Tm.lift, Interp.interpP, Interpretation.val]
      exact I.var_lift eop x γ
  | _, _, .pop p v, γ => by
      simp only [Tm.lift, Interp.interpP, Interpretation.val]
      rw [← proof_interpP_lift v γ]
      exact tyTo_tyOf I.base _ _
  | _, _, .let_ v w, γ => by
      simp only [Tm.lift, Interp.interpP, Interpretation.val]
      rw [← proof_interpP_lift v γ]
      exact proof_interpP_lift w (γ, (I.interpExt K eop).interpP v.lift γ)
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, γ => by
      simp only [Tm.lift, Interp.interpP, Interpretation.val]
      exact Prod.ext (proof_interpP_lift v γ) (proof_interpP_lift w γ)
  | _, _, .letpair v w, γ => by
      simp only [Tm.lift, Interp.interpP, Interpretation.val]
      rw [← proof_interpP_lift v γ]
      exact proof_interpP_lift w ((γ, ((I.interpExt K eop).interpP v.lift γ).1),
        ((I.interpExt K eop).interpP v.lift γ).2)
  | _, _, .inl v, γ => by
      simp only [Tm.lift, Interp.interpP, Interpretation.val]
      exact congrArg Sum.inl (proof_interpP_lift v γ)
  | _, _, .inr v, γ => by
      simp only [Tm.lift, Interp.interpP, Interpretation.val]
      exact congrArg Sum.inr (proof_interpP_lift v γ)
  | _, _, .case v w₁ w₂, γ => by
      simp only [Tm.lift, Interp.interpP, Interpretation.val]
      rw [← proof_interpP_lift v γ]
      show tyTo I.base _ (Sum.elim _ _ ((I.interpExt K eop).interpP v.lift γ)) = _
      rcases (I.interpExt K eop).interpP v.lift γ with a | b
      · exact proof_interpP_lift w₁ (γ, a)
      · exact proof_interpP_lift w₂ (γ, b)
  | _, _, .abort v, γ => ((I.interpExt K eop).interpP v.lift γ : PEmpty).elim

end Ref.Model

end SSA.Designated
