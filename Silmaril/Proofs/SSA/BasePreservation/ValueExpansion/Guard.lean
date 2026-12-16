module

public import Silmaril.SSA.BasePreservation.BindBeta.Thms

/-! Changing the pure arguments of an embedded program.
An arbitrary frame can record where the substitutions agree. -/

public section

namespace SSA.BasePreservation.ValueExpansion.Proofs
open Ref SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}
  {F : Assn (model N) Γ} {σ τ : Subst Δ Γ}

def Agree (F : Assn (model N) Γ) (σ τ : Subst Δ Γ) : Prop :=
  ∀ γ, (F.sat γ).Nonempty → (model N).substEnv σ γ = (model N).substEnv τ γ

theorem Agree.lift (e : Agree F σ τ) : Agree (F.wk (A := A)) σ.lift τ.lift := by
  rintro ⟨γ, x⟩ h
  rw [Model.substEnv_lift, Model.substEnv_lift, e γ h]

theorem Agree.wk (e : Agree F σ τ) :
    Agree (F.wk (A := A)) (σ.comp (Subst.ofRen Ren.wk)) (τ.comp (Subst.ofRen Ren.wk)) := by
  rintro ⟨γ, x⟩ h
  rw [Model.substEnv_comp, Model.substEnv_comp, Model.substEnv_ofRen, Model.renEnv_wk, e γ h]

theorem Agree.frame (e : Agree F σ τ) (G : Assn (model N) Γ) : Agree (G.star F) σ τ :=
  fun γ ⟨_, _, w, _, hw, _⟩ => e γ ⟨w, hw⟩

theorem Agree.value (e : Agree F σ τ) (v : Tm sig .pure Δ A) (γ : (model N).env Γ)
    (h : (F.sat γ).Nonempty) : (model N).val (v.subst σ) γ = (model N).val (v.subst τ) γ := by
  rw [Model.val_subst, Model.val_subst, e γ h]

theorem same_star {P Q : Assn (model N) Γ} (h : ∀ γ, (F.sat γ).Nonempty → P.sat γ = Q.sat γ) :
    P.star F = Q.star F := by
  apply Assn.ext
  intro γ
  by_cases he : (F.sat γ).Nonempty
  · simp only [Assn.star, h γ he]
  · ext w
    exact ⟨fun ⟨_, b, _, hb, _⟩ => (he ⟨b, hb⟩).elim, fun ⟨_, b, _, hb, _⟩ => (he ⟨b, hb⟩).elim⟩

theorem wk_template {l : sig.LTy} {X : sig.CTy} (u : LTm sig Δ l X) (σ : Subst Δ Γ) :
    ((embed (model N) u).subst σ).wk (A := A) = (embed (model N) u).subst (σ.comp (Subst.ofRen Ren.wk)) := by
  rw [wk_eq_subst, subst_subst]

end SSA.BasePreservation.ValueExpansion.Proofs
