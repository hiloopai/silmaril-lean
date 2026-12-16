module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Restrict.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Restrict.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open Ref

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {𝒟' : S'.BaseDes} {W : Type}
  [NomSepAlg 𝔸 W]

variable (I' : Model 𝔸 𝒟' W) (h : Sig.Hom S S') (𝒟 : S.BaseDes)
  (hf : h.eop 𝒟.flip.op = I'.flip.op) (hl : h.base 𝒟.loc = I'.loc)

theorem proof_val_map : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I'.restrict h 𝒟 hf hl).env Γ) →
    I'.val (v.map h) (EnvDen.toMap h.base I'.base Γ γ) =
      TyDen.toMap h.base I'.base A ((I'.restrict h 𝒟 hf hl).val v γ)
  | _, _, .var x, γ => by
      simp only [Tm.map, Interpretation.val]
      exact var_map I' h 𝒟 hf hl x γ
  | _, _, .pop p v, γ => by
      simp only [Tm.map, Interpretation.val, val_castTy]
      rw [proof_val_map v γ]
      exact (TyDen.toMap_ofMap h.base I'.base _ _).symm
  | _, _, .let_ v w, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ]
      exact proof_val_map w (γ, (I'.restrict h 𝒟 hf hl).val v γ)
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ, proof_val_map w γ]
      rfl
  | _, _, .letpair v w, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ]
      exact proof_val_map w ((γ, ((I'.restrict h 𝒟 hf hl).val v γ).1),
        ((I'.restrict h 𝒟 hf hl).val v γ).2)
  | _, _, .inl v, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ]
      rfl
  | _, _, .inr v, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ]
      rfl
  | _, _, .case v w₁ w₂, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ]
      cases hv : (I'.restrict h 𝒟 hf hl).val v γ with
      | inl a => exact proof_val_map w₁ (γ, a)
      | inr b => exact proof_val_map w₂ (γ, b)
  | _, _, .abort v, γ => ((I'.restrict h 𝒟 hf hl).val v γ).elim

end Ref.Model

end SSA.Designated
