module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Model.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Model.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] {B : Type}

theorem TyDen.proof_cases_of_bool {base : B → Type} {A : Ty B} (h : A = .sum .unit .unit)
    (b : TyDen base A) :
    b = cast (congrArg (TyDen base) h.symm) (Sum.inl PUnit.unit) ∨
      b = cast (congrArg (TyDen base) h.symm) (Sum.inr PUnit.unit) := by
  subst h
  rcases b with u | u
  · exact Or.inl rfl
  · exact Or.inr rfl

end Ref

namespace Ref.ModelD16

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : ModelD16 𝔸 S W)

theorem proof_var_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → (γ : I.env Γ) →
    I.var x (π • γ) = π • I.var x γ
  | _ :: _, _, .z, _ => rfl
  | _ :: _, _, .s x, γ => proof_var_smul π x γ.1

theorem proof_val_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : I.env Γ) → I.val v (π • γ) = π • I.val v γ
  | _, _, .var x, γ => by
      simp only [val]
      exact I.proof_var_smul π x γ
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

end Ref.ModelD16

end SSA
