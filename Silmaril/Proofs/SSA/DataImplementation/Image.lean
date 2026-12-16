module

public import Silmaril.SSA.DataImplementation.Image.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

public section

namespace SSA.Ref.DataImplementation.Image.Proofs

open ImplementationMaps

variable {S T : Sig} (F : Image S T) {Γ Δ : Ctx S} {A B : S.Ty}

theorem table_var {P : T.Ty → Type} (f : ∀ ⦃A⦄, Var Γ A → P (F.ty A)) (x : Var Γ A) :
    F.table Γ f (F.var x) = f x := by
  induction x with
  | z => rfl
  | s _ ih => exact ih (fun _ y => f (.s y))

theorem table_ext {P : T.Ty → Type} {f g : ∀ ⦃B⦄, Var (F.ctx Γ) B → P B}
    (h : ∀ ⦃A⦄ (x : Var Γ A), f (F.var x) = g (F.var x)) : @f = @g := by
  induction Γ with
  | nil => funext _ x; cases x
  | cons A Γ ih =>
    have e := ih (f := fun _ y => f (.s y)) (g := fun _ y => g (.s y)) (fun _ y => h (.s y))
    funext B x
    cases x with
    | z => exact h .z
    | s y => exact congrFun (congrFun e B) y

theorem ren_var (ρ : Ren Γ Δ) (x : Var Γ A) : F.ren ρ (F.var x) = F.var (ρ x) :=
  table_var F _ x

theorem sub_var (σ : Subst Γ Δ) (x : Var Γ A) : F.sub σ (F.var x) = F.value (σ x) :=
  table_var F _ x

theorem ren_lift (ρ : Ren Γ Δ) :
    F.ren (ρ.lift (A := A)) = (F.ren ρ).lift := by
  apply table_ext F
  intro _ x
  rw [ren_var]
  cases x <;> simp [var, Ren.lift, ren_var]

theorem ren_wk : F.ren (Ren.wk (A := A) (Γ := Γ)) = Ren.wk :=
  table_ext F fun _ x => ren_var F _ x

theorem ren_swap : F.ren (Ren.swap (A := A) (B := B) (Γ := Γ)) = Ren.swap := by
  apply table_ext F
  intro _ x
  rw [ren_var]
  cases x with
  | z => rfl
  | s y => cases y <;> rfl

theorem value_ren (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    F.value (v.ren ρ) = (F.value v).ren (F.ren ρ) := by
  induction Γ, A, v using Image.value.induct generalizing Δ <;>
    simp [Tm.ren, value, ren_var, ren_lift, Tm.ren_subst, argument_renR, *]

theorem sub_lift (σ : Subst Γ Δ) :
    F.sub (σ.lift (A := A)) = (F.sub σ).lift := by
  apply table_ext F
  intro _ x
  rw [sub_var]
  cases x <;> simp [var, value, Subst.lift, Tm.wk, sub_var, value_ren, ren_wk]

theorem value_subst (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    F.value (v.subst σ) = (F.value v).subst (F.sub σ) := by
  induction Γ, A, v using Image.value.induct generalizing Δ <;>
    simp [Tm.subst, value, sub_var, sub_lift, Tm.subst_subst, argument_comp, *]

theorem sub_cons (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    F.sub (σ.cons v) = (F.sub σ).cons (F.value v) := by
  apply table_ext F
  intro _ x
  rw [sub_var]
  cases x <;> simp [var, Subst.cons, sub_var]

theorem sub_id : F.sub (Subst.id Γ) = Subst.id (F.ctx Γ) :=
  table_ext F fun _ x => by simp [sub_var, Subst.id, value]

theorem sub_wk : F.sub (Subst.wk (A := A) (Γ := Γ)) = Subst.wk :=
  table_ext F fun _ x => by simp [sub_var, Subst.wk, var, value]

theorem sub_pair : F.sub (Subst.pair (Γ := Γ) (A := A) (B := B)) = Subst.pair := by
  apply table_ext F
  intro _ x
  rw [sub_var]
  cases x <;> simp [Subst.pair, Subst.cons, Subst.wk₂, var, value]

end SSA.Ref.DataImplementation.Image.Proofs
