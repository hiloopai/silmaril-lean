module

public import Silmaril.SSA.DataImplementation.Values.Defs

import Silmaril.Proofs.SSA.DataImplementation.Values

/-! Decoding commutes with pure evaluation, substitution and name permutations. -/

public section

namespace SSA.Ref.DataImplementation.Values

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J)
  {Γ Δ : Ctx S} {A : S.Ty}

theorem ty_smul (A : S.Ty) (π : FinPerm 𝔸) (x : J.ty (F.ty A)) :
    V.ty A (π • x) = π • V.ty A x :=
  Proofs.ty_smul V A π x

theorem env_smul (Γ : Ctx S) (π : FinPerm 𝔸) (γ : J.env (F.ctx Γ)) :
    V.env Γ (π • γ) = π • V.env Γ γ :=
  Proofs.env_smul V Γ π γ

theorem lab_smul (l : S.LTy) (π : FinPerm 𝔸) (x : J.lab (F.lab l)) :
    V.lab l (π • x) = π • V.lab l x :=
  Proofs.lab_smul V l π x

theorem var (x : Var Γ A) (γ : J.env (F.ctx Γ)) :
    V.ty A (J.var (F.var x) γ) = I.var x (V.env Γ γ) :=
  Proofs.var V x γ

theorem argument_env {Δ : Ctx T} {B : T.Ty} (v : Tm T .pure Δ B) (δ : J.env Δ) :
    J.substEnv (argument v) δ = ((), J.val v δ) :=
  Proofs.argument_env v δ

theorem val (v : Tm S .pure Γ A) (γ : J.env (F.ctx Γ)) :
    V.ty A (J.val (F.value v) γ) = I.val v (V.env Γ γ) :=
  Proofs.val V v γ

theorem substEnv (σ : Subst Γ Δ) (γ : J.env (F.ctx Δ)) :
    V.env Γ (J.substEnv (F.sub σ) γ) = I.substEnv σ (V.env Δ γ) :=
  Proofs.substEnv V σ γ

theorem renEnv (ρ : Ren Γ Δ) (γ : J.env (F.ctx Δ)) :
    V.env Γ (J.renEnv (F.ren ρ) γ) = I.renEnv ρ (V.env Δ γ) :=
  Proofs.renEnv V ρ γ

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem inv_smul (e : X ≃ Y) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)
    (π : FinPerm 𝔸) (y : Y) : e.symm (π • y) = π • e.symm y :=
  Proofs.inv_smul e he π y

theorem support (e : X ≃ Y) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)
    (x : X) : supp (𝔸 := 𝔸) (e x) = supp x :=
  Proofs.support e he x

end SSA.Ref.DataImplementation.Values
