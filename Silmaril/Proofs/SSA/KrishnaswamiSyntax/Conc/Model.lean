module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Model.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Model.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace ThrModel

variable {I : Interpretation 𝔸 S W} (T : ThrModel I)

theorem proof_val_eq : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (γ : I.env Γ) →
    T.parts.val v γ = I.val v γ
  | _, _, .var x, γ => by
      simp only [Interpretation.val]
      induction x with
      | z => rfl
      | s x ih => exact ih γ.1
  | _, _, .pop p v, γ => by
      simp only [Interpretation.val]
      rw [proof_val_eq v γ]
  | _, _, .let_ v w, γ => by
      simp only [Interpretation.val]
      rw [proof_val_eq v γ]
      exact proof_val_eq w (γ, I.val v γ)
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, γ => by
      simp only [Interpretation.val]
      rw [proof_val_eq v γ, proof_val_eq w γ]
  | _, _, .letpair v w, γ => by
      simp only [Interpretation.val]
      rw [proof_val_eq v γ]
      exact proof_val_eq w ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, .inl v, γ => by
      simp only [Interpretation.val]
      rw [proof_val_eq v γ]
  | _, _, .inr v, γ => by
      simp only [Interpretation.val]
      rw [proof_val_eq v γ]
  | _, _, .case v w₁ w₂, γ => by
      simp only [Interpretation.val]
      rw [proof_val_eq v γ]
      cases I.val v γ with
      | inl a => exact proof_val_eq w₁ (γ, a)
      | inr b => exact proof_val_eq w₂ (γ, b)
  | _, _, .abort v, γ => (I.val v γ).elim

end ThrModel

end Ref

end SSA.Interpreted
