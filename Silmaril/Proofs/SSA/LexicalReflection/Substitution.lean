module

public import Silmaril.SSA.LexicalReflection.Substitution.Defs

/-! Syntax identities for composition. The value identities follow
the argument of Silmaril's independent LexEquations closure proofs. -/

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations

variable {S : Sig} {Γ Δ Θ K L M N : Ctx S} {A B : S.Ty}

theorem ren_subst (r : Rgn S Γ L) (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    (r.ren ρ).subst σ = r.subst (Subst.renL ρ σ) := by
  induction r generalizing Δ Θ <;> simp_all only [Rgn.subst, Rgn.ren, Tm.subst_ren, Subst.lift_renL]

theorem subst_ren (r : Rgn S Γ L) (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (r.subst σ).ren ρ = r.subst (σ.renR ρ) := by
  induction r generalizing Δ Θ <;> simp_all only [Rgn.subst, Rgn.ren, Tm.ren_subst, Subst.lift_renR]

theorem lren_subst (r : Rgn S Γ K) (ρ : Ren K L) (σ : Subst Γ Δ) :
    (r.lren ρ).subst σ = (r.subst σ).lren ρ := by
  induction r generalizing Δ L <;> simp_all only [Rgn.subst, Rgn.lren]

theorem wk_subst (r : Rgn S (A :: Γ) L) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := B)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift := by
  simp only [ren_subst, subst_ren, ← Subst.lift_renL, ← Subst.lift_renR, Subst.renL_wk_lift]

private theorem values_wk (f : LSubst S Γ K L) (σ : Subst Γ Δ) :
    values f.wk (σ.lift (A := A)) = (values f σ).wk := by
  funext B x
  exact wk_subst _ _

private theorem values_up (f : LSubst S Γ K L) (σ : Subst Γ Δ) (N : Ctx S) :
    values (f.up N) σ = (values f σ).up N := by
  funext B x
  refine Var.appCases N (motive := fun z => values (f.up N) σ z = (values f σ).up N z) ?_ ?_ x
  · intro y
    simp only [values, LSubst.up, Var.appCases_appL, Rgn.subst, Tm.subst, Subst.lift, Tm.up_pure]
  · intro y
    simp only [values, LSubst.up, Var.appCases_appR, lren_subst]

theorem lsubst_subst (r : Rgn S Γ K) (f : LSubst S Γ K L) (σ : Subst Γ Δ) :
    (r.lsubst f).subst σ = (r.subst σ).lsubst (values f σ) := by
  induction r generalizing L Δ with
  | br =>
    simp only [lsubst, Rgn.subst, values, Rgn.subst₁, region_subst_comp, Subst.lift_comp_cons,
      Subst.cons_comp, Subst.id_comp, Subst.comp_id]
  | let_ | letpair | case | wh => simp_all only [Rgn.lsubst, Rgn.subst, values_wk, values_up]

theorem lsubst_ren (r : Rgn S Γ K) (f : LSubst S Γ K L) (ρ : Ren Γ Δ) :
    (r.lsubst f).ren ρ = (r.ren ρ).lsubst (fun _ x => (f x).ren ρ.lift) := by
  rw [← region_subst_ofRen, lsubst_subst, region_subst_ofRen]
  congr 1
  funext A x
  simp only [values, Subst.lift_ofRen, region_subst_ofRen]

private theorem pre_up (ρ : Ren K L) (f : LSubst S Γ L M) (N : Ctx S) :
    pre (Ren.appLift N ρ) (f.up N) = (pre ρ f).up N := by
  funext A x
  refine Var.appCases N (motive := fun z =>
    pre (Ren.appLift N ρ) (f.up N) z = (pre ρ f).up N z) ?_ ?_ x
  · intro y
    simp only [pre, Ren.appLift_appL, LSubst.up, Var.appCases_appL]
  · intro y
    simp only [pre, Ren.appLift_appR, LSubst.up, Var.appCases_appR]

theorem lren_lsubst (r : Rgn S Γ K) (ρ : Ren K L) (f : LSubst S Γ L M) :
    (r.lren ρ).lsubst f = r.lsubst (pre ρ f) := by
  have wk : ∀ {Γ K L M : Ctx S} {A : S.Ty} (ρ : Ren K L) (f : LSubst S Γ L M),
      pre ρ (f.wk (B := A)) = (pre ρ f).wk := by intros; rfl
  induction r generalizing L M with
  | br => rfl
  | let_ | letpair | case | wh => simp_all only [lren, lsubst, pre_up]

theorem post_wk (f : LSubst S Γ K L) (ρ : Ren L M) :
    post (f.wk (B := A)) ρ = (post f ρ).wk := by
  funext B x
  exact (Rgn.ren_lren _ _ _).symm

private theorem post_up (f : LSubst S Γ K L) (ρ : Ren L M) (N : Ctx S) :
    post (f.up N) (Ren.appLift N ρ) = (post f ρ).up N := by
  funext A x
  refine Var.appCases N (motive := fun z =>
    post (f.up N) (Ren.appLift N ρ) z = (post f ρ).up N z) ?_ ?_ x
  · intro y
    simp only [post, LSubst.up, Var.appCases_appL, lren, Ren.appLift_appL]
  · intro y
    simp only [post, LSubst.up, Var.appCases_appR, lren_lren]
    congr 1
    funext B z
    exact Ren.appLift_appR ρ N z

theorem lsubst_lren (r : Rgn S Γ K) (f : LSubst S Γ K L) (ρ : Ren L M) :
    (r.lsubst f).lren ρ = r.lsubst (post f ρ) := by
  induction r generalizing L M with
  | br => exact (lren_subst _ _ _).symm
  | let_ | letpair | case | wh => simp_all only [lren, lsubst, post_up, post_wk]

private theorem compose_wk (f : LSubst S Γ K L) (g : LSubst S Γ L M) :
    compose (f.wk (B := A)) g.wk = (compose f g).wk := by
  funext B x
  simp only [compose, LSubst.wk, lsubst_ren]
  congr 1
  funext C y
  simp only [LSubst.wk, Rgn.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift]

private theorem compose_up (f : LSubst S Γ K L) (g : LSubst S Γ L M) (N : Ctx S) :
    compose (f.up N) (g.up N) = (compose f g).up N := by
  funext A x
  refine Var.appCases N (motive := fun z =>
    compose (f.up N) (g.up N) z = (compose f g).up N z) ?_ ?_ x
  · intro y
    simp only [compose, LSubst.up, Var.appCases_appL, lsubst, LSubst.wk,
      Rgn.ren, Rgn.subst₁, Rgn.subst, Tm.ren, Ren.lift, Tm.subst, Subst.cons, Tm.up]
  · intro y
    simp only [compose, LSubst.up, Var.appCases_appR, lren_lsubst, lsubst_lren]
    congr 1
    funext B z
    simp only [pre, post, LSubst.wk, LSubst.up, Ren.appR, Var.appCases_appR, Rgn.ren_lren]

theorem lsubst_comp (r : Rgn S Γ K) (f : LSubst S Γ K L) (g : LSubst S Γ L M) :
    (r.lsubst f).lsubst g = r.lsubst (compose f g) := by
  induction r generalizing L M with
  | br =>
    simp only [lsubst, compose, Rgn.subst₁, lsubst_subst]
    congr 1
    funext A x
    simp only [values, LSubst.wk, ren_subst, ← Subst.lift_renL, Subst.renL_wk_cons,
      Subst.lift_id, region_subst_id]
  | let_ | letpair | case | wh => simp_all only [lsubst, compose_wk, compose_up]

end SSA.LexicalReflection.Proofs
