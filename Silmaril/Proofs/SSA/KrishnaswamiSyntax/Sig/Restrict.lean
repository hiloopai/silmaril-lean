module

public import Silmaril.SSA.KrishnaswamiSyntax.Sig.Restrict.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Restrict.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom

open Ref

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable (I' : Model 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
  (hf : h.eop flip.op = I'.flip.op) (loc : S.Base) (hl : h.base loc = I'.loc)

theorem proof_val_map : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I'.restrict h flip hf loc hl).env Γ) →
    I'.val (v.map h) (EnvDen.toMap h.base I'.base Γ γ) =
      TyDen.toMap h.base I'.base A ((I'.restrict h flip hf loc hl).val v γ)
  | _, _, .var x, γ => by
      simp only [Tm.map, Interpretation.val]
      exact var_map I' h flip hf loc hl x γ
  | _, _, .pop p v, γ => by
      simp only [Tm.map, Interpretation.val, val_castTy]
      rw [proof_val_map v γ]
      exact (TyDen.toMap_ofMap h.base I'.base _ _).symm
  | _, _, .let_ v w, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ]
      exact proof_val_map w (γ, (I'.restrict h flip hf loc hl).val v γ)
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ, proof_val_map w γ]
      rfl
  | _, _, .letpair v w, γ => by
      simp only [Tm.map, Interpretation.val]
      rw [proof_val_map v γ]
      exact proof_val_map w ((γ, ((I'.restrict h flip hf loc hl).val v γ).1),
        ((I'.restrict h flip hf loc hl).val v γ).2)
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
      cases hv : (I'.restrict h flip hf loc hl).val v γ with
      | inl a => exact proof_val_map w₁ (γ, a)
      | inr b => exact proof_val_map w₂ (γ, b)
  | _, _, .abort v, γ => ((I'.restrict h flip hf loc hl).val v γ).elim

end Ref.Model

end SSA.Interpreted
