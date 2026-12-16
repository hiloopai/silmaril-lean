module

public import Silmaril.SSA.DataImplementation.Image.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

import Silmaril.Proofs.SSA.DataImplementation.Image

/-! Binder transport for substitutions of arbitrary types and open values. -/

public section

namespace SSA.Ref.DataImplementation.Image

open ImplementationMaps

variable {S T : Sig} (F : Image S T) {Γ Δ : Ctx S} {A B : S.Ty}

theorem table_var {P : T.Ty → Type} (f : ∀ ⦃A⦄, Var Γ A → P (F.ty A)) (x : Var Γ A) :
    F.table Γ f (F.var x) = f x :=
  Proofs.table_var F f x

theorem table_ext {P : T.Ty → Type} {f g : ∀ ⦃B⦄, Var (F.ctx Γ) B → P B}
    (h : ∀ ⦃A⦄ (x : Var Γ A), f (F.var x) = g (F.var x)) : @f = @g :=
  Proofs.table_ext F h

theorem ren_var (ρ : Ren Γ Δ) (x : Var Γ A) : F.ren ρ (F.var x) = F.var (ρ x) :=
  Proofs.ren_var F ρ x

theorem sub_var (σ : Subst Γ Δ) (x : Var Γ A) : F.sub σ (F.var x) = F.value (σ x) :=
  Proofs.sub_var F σ x

theorem ren_lift (ρ : Ren Γ Δ) :
    F.ren (ρ.lift (A := A)) = (F.ren ρ).lift :=
  Proofs.ren_lift F ρ

theorem ren_wk : F.ren (Ren.wk (A := A) (Γ := Γ)) = Ren.wk :=
  Proofs.ren_wk F

theorem ren_swap : F.ren (Ren.swap (A := A) (B := B) (Γ := Γ)) = Ren.swap :=
  Proofs.ren_swap F

theorem value_ren (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    F.value (v.ren ρ) = (F.value v).ren (F.ren ρ) :=
  Proofs.value_ren F v ρ

theorem sub_lift (σ : Subst Γ Δ) :
    F.sub (σ.lift (A := A)) = (F.sub σ).lift :=
  Proofs.sub_lift F σ

theorem value_subst (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    F.value (v.subst σ) = (F.value v).subst (F.sub σ) :=
  Proofs.value_subst F v σ

theorem sub_cons (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    F.sub (σ.cons v) = (F.sub σ).cons (F.value v) :=
  Proofs.sub_cons F σ v

theorem sub_id : F.sub (Subst.id Γ) = Subst.id (F.ctx Γ) :=
  Proofs.sub_id F

theorem sub_wk : F.sub (Subst.wk (A := A) (Γ := Γ)) = Subst.wk :=
  Proofs.sub_wk F

theorem sub_pair : F.sub (Subst.pair (Γ := Γ) (A := A) (B := B)) = Subst.pair :=
  Proofs.sub_pair F

end SSA.Ref.DataImplementation.Image
