module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Ren.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Ren.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace Interpretation

variable (I : Interpretation 𝔸 𝒟 W)

theorem proof_env_ext : {Γ : Ctx S} → {γ γ' : I.env Γ} →
    (∀ (A : S.Ty) (x : Var Γ A), I.var x γ = I.var x γ') → γ = γ'
  | [], _, _, _ => rfl
  | _ :: _, (γ, a), (γ', a'), h => by
    have h1 : a = a' := h _ .z
    have h2 : γ = γ' := proof_env_ext fun A x => h A (.s x)
    rw [h1, h2]

theorem proof_var_renEnv {Δ : Ctx S} : {Γ : Ctx S} → (ρ : Ren Γ Δ) → (δ : I.env Δ) → {A : S.Ty} →
    (x : Var Γ A) → I.var x (I.renEnv ρ δ) = I.var (ρ x) δ
  | _ :: _, _, _, _, .z => rfl
  | _ :: _, ρ, δ, _, .s x => proof_var_renEnv (fun _ x => ρ (.s x)) δ x

theorem proof_renEnv_lift {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (δ : I.env Δ) (a : I.ty A) :
    I.renEnv (ρ.lift (A := A)) ((δ, a) : I.env (A :: Δ)) = (I.renEnv ρ δ, a) :=
  I.proof_env_ext fun B x => by
    rw [proof_var_renEnv]
    cases x with
    | z => rfl
    | s x => exact (I.proof_var_renEnv ρ δ x).symm

theorem proof_val_ren : {Γ Δ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (ρ : Ren Γ Δ) →
    (δ : I.env Δ) → I.val (v.ren ρ) δ = I.val v (I.renEnv ρ δ)
  | _, _, _, .var x, ρ, δ => by
      simp only [Tm.ren, val]
      exact (I.proof_var_renEnv ρ δ x).symm
  | _, _, _, .pop p v, ρ, δ => by
      simp only [Tm.ren, val]
      rw [proof_val_ren v ρ δ]
  | _, _, _, .let_ v w, ρ, δ => by
      simp only [Tm.ren, val]
      rw [proof_val_ren v ρ δ, proof_val_ren w ρ.lift, proof_renEnv_lift]
  | _, _, _, .unit, _, _ => rfl
  | _, _, _, .pair v w, ρ, δ => by
      simp only [Tm.ren, val]
      rw [proof_val_ren v ρ δ, proof_val_ren w ρ δ]
  | _, _, _, .letpair v w, ρ, δ => by
      simp only [Tm.ren, val]
      rw [proof_val_ren v ρ δ, proof_val_ren w ρ.lift.lift, proof_renEnv_lift, proof_renEnv_lift]
  | _, _, _, .inl v, ρ, δ => by
      simp only [Tm.ren, val]
      rw [proof_val_ren v ρ δ]
  | _, _, _, .inr v, ρ, δ => by
      simp only [Tm.ren, val]
      rw [proof_val_ren v ρ δ]
  | _, _, _, .case v w₁ w₂, ρ, δ => by
      simp only [Tm.ren, val]
      rw [proof_val_ren v ρ δ]
      cases I.val v (I.renEnv ρ δ) with
      | inl a => simp only; rw [proof_val_ren w₁ ρ.lift, proof_renEnv_lift]
      | inr b => simp only; rw [proof_val_ren w₂ ρ.lift, proof_renEnv_lift]
  | _, _, _, .abort v, ρ, δ => (I.val v (I.renEnv ρ δ)).elim

end Interpretation

variable {I : Interpretation 𝔸 𝒟 W}

variable {I : Model 𝔸 𝒟 W}

theorem LTyR.proof_at_smul {Γ : Ctx S} {l : S.LTy} (L : LTyR I♭ Γ l) (π : FinPerm 𝔸) (γ : I.env Γ)
    (e : I.lab l) : L.at (π • γ) (π • e) = π • L.at γ e := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h
    have := LTyR.at_smul_mem π⁻¹ L _ _ w h
    rwa [inv_smul_smul, inv_smul_smul] at this
  · intro h
    have := LTyR.at_smul_mem π L γ e _ h
    rwa [smul_inv_smul] at this

end Ref

end SSA.Designated
