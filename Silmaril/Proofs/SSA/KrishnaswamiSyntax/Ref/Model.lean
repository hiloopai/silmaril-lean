module

public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Model.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Model.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom

namespace Ref.Interpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : Interpretation 𝔸 S W)

theorem proof_val_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : I.env Γ) → I.val v (π • γ) = π • I.val v γ
  | _, _, .var x, γ => by
      simp only [val]
      exact I.var_smul π x γ
  | _, _, .pop p v, γ => by
      simp only [val]
      rw [proof_val_smul π v γ, I.pop_smul]
  | _, _, .let_ v w, γ => by
      simp only [val]
      rw [proof_val_smul π v γ]
      exact proof_val_smul π w (γ, I.val v γ)
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, γ => by
      simp only [val]
      rw [proof_val_smul π v γ, proof_val_smul π w γ]
      rfl
  | _, _, .letpair v w, γ => by
      simp only [val]
      rw [proof_val_smul π v γ]
      exact proof_val_smul π w ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, .inl v, γ => by
      simp only [val]
      rw [proof_val_smul π v γ]
      rfl
  | _, _, .inr v, γ => by
      simp only [val]
      rw [proof_val_smul π v γ]
      rfl
  | _, _, .case v w₁ w₂, γ => by
      simp only [val]
      rw [proof_val_smul π v γ]
      cases h : I.val v γ with
      | inl a => exact proof_val_smul π w₁ (γ, a)
      | inr b => exact proof_val_smul π w₂ (γ, b)
  | _, _, .abort v, γ => (I.val v γ).elim

end Ref.Interpretation

end SSA.Interpreted
