module

public import Silmaril.SSA.DataImplementation.Values.Defs

public section

namespace SSA.Ref.DataImplementation.Values.Proofs

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J)
  {Γ Δ : Ctx S} {A : S.Ty}

theorem ty_smul (A : S.Ty) (π : FinPerm 𝔸) (x : J.ty (F.ty A)) :
    V.ty A (π • x) = π • V.ty A x := by
  induction A with
  | base x => exact V.equivariant _ _ _
  | unit | zero => rfl
  | prod A B i j => exact congrArg₂ Prod.mk (i x.1) (j x.2)
  | sum A B i j => cases x with
    | inl x => exact congrArg Sum.inl (i x)
    | inr x => exact congrArg Sum.inr (j x)

theorem env_smul (Γ : Ctx S) (π : FinPerm 𝔸) (γ : J.env (F.ctx Γ)) :
    V.env Γ (π • γ) = π • V.env Γ γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg₂ Prod.mk (ih γ.1) (ty_smul V A π γ.2)

theorem lab_smul (l : S.LTy) (π : FinPerm 𝔸) (x : J.lab (F.lab l)) :
    V.lab l (π • x) = π • V.lab l x := by
  induction l with
  | arr A => exact ty_smul V A π x
  | top => rfl
  | prod L M i j => cases x with
    | inl x => exact congrArg Sum.inl (i x)
    | inr x => exact congrArg Sum.inr (j x)

theorem var (x : Var Γ A) (γ : J.env (F.ctx Γ)) :
    V.ty A (J.var (F.var x) γ) = I.var x (V.env Γ γ) := by
  induction x with
  | z => rfl
  | s _ ih => exact ih γ.1

theorem argument_env {Δ : Ctx T} {B : T.Ty} (v : Tm T .pure Δ B) (δ : J.env Δ) :
    J.substEnv (argument v) δ = ((), J.val v δ) := by
  apply J.env_ext
  intro _ x
  rw [J.var_substEnv]
  cases x with
  | z => rfl
  | s y => cases y

theorem val (v : Tm S .pure Γ A) (γ : J.env (F.ctx Γ)) :
    V.ty A (J.val (F.value v) γ) = I.val v (V.env Γ γ) := by
  induction Γ, A, v using Image.value.induct <;> simp only [Image.value, Model.val]
  case case1 => exact var V _ γ
  case case2 p v ih =>
    rw [J.val_subst, argument_env, V.pop, ih]
  case case4 v w i j => rw [j, ← i]; rfl
  case case5 v w i j => exact congrArg₂ Prod.mk (i γ) (j γ)
  case case6 v w i j => rw [j, ← i]; rfl
  case case7 v ih => exact congrArg Sum.inl (ih γ)
  case case8 v ih => exact congrArg Sum.inr (ih γ)
  case case9 v r s i j k =>
    rw [← i]
    cases J.val (F.value v) γ with
    | inl x => exact j (γ, x)
    | inr x => exact k (γ, x)
  case case10 v ih => exact (J.val (F.value v) γ).elim

theorem substEnv (σ : Subst Γ Δ) (γ : J.env (F.ctx Δ)) :
    V.env Γ (J.substEnv (F.sub σ) γ) = I.substEnv σ (V.env Δ γ) := by
  apply I.env_ext
  intro _ x
  rw [← var, J.var_substEnv, F.sub_var, val, I.var_substEnv]

theorem renEnv (ρ : Ren Γ Δ) (γ : J.env (F.ctx Δ)) :
    V.env Γ (J.renEnv (F.ren ρ) γ) = I.renEnv ρ (V.env Δ γ) := by
  apply I.env_ext
  intro _ x
  rw [← var, J.var_renEnv, F.ren_var, var, I.var_renEnv]

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem inv_smul (e : X ≃ Y) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)
    (π : FinPerm 𝔸) (y : Y) : e.symm (π • y) = π • e.symm y := by
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

theorem support (e : X ≃ Y) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)
    (x : X) : supp (𝔸 := 𝔸) (e x) = supp x := by
  apply Finset.Subset.antisymm (supp_map_subset e he x)
  simpa only [e.symm_apply_apply] using supp_map_subset e.symm (inv_smul e he) (e x)

end SSA.Ref.DataImplementation.Values.Proofs
