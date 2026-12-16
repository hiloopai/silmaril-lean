module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Model.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Model.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace ThrModelD16

variable {I : ModelD16 𝔸 S W} (T : ThrModelD16 I)

theorem proof_val_eq : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (γ : I.env Γ) →
    T.parts.val v γ = I.val v γ
  | _, _, .var x, γ => by
      simp only [ModelD16.val]
      induction x with
      | z => rfl
      | s x ih => exact ih γ.1
  | _, _, .pop p v, γ => by
      simp only [ModelD16.val]
      rw [proof_val_eq v γ]
  | _, _, .let_ v w, γ => by
      simp only [ModelD16.val]
      rw [proof_val_eq v γ]
      exact proof_val_eq w (γ, I.val v γ)
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, γ => by
      simp only [ModelD16.val]
      rw [proof_val_eq v γ, proof_val_eq w γ]
  | _, _, .letpair v w, γ => by
      simp only [ModelD16.val]
      rw [proof_val_eq v γ]
      exact proof_val_eq w ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, .inl v, γ => by
      simp only [ModelD16.val]
      rw [proof_val_eq v γ]
  | _, _, .inr v, γ => by
      simp only [ModelD16.val]
      rw [proof_val_eq v γ]
  | _, _, .case v w₁ w₂, γ => by
      simp only [ModelD16.val]
      rw [proof_val_eq v γ]
      cases I.val v γ with
      | inl a => exact proof_val_eq w₁ (γ, a)
      | inr b => exact proof_val_eq w₂ (γ, b)
  | _, _, .abort v, γ => (I.val v γ).elim

end ThrModelD16

end Ref

end SSA
