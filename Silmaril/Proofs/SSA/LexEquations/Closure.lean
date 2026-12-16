module

public import Silmaril.SSA.LexEquations.Region.Thms

/-! Substitution on the unextended region proof system. The variable equations
follow Krishnaswami's `lean/SSA/Iter/SubstLemmas.lean` in *ssa-v2*. -/

public section

namespace SSA.LexEquations.Proofs

open Rgn

variable {S : Sig} {Γ Δ Θ K L N M : Ctx S} {A B C : S.Ty}

theorem rsubst_id (r : Rgn S Γ L) : r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all only [Rgn.subst, Tm.subst_id, Subst.lift_id]

theorem rsubst_comp (r : Rgn S Γ L) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (r.subst σ).subst τ = r.subst (σ.comp τ) := by
  induction r generalizing Δ Θ <;>
    simp_all only [Rgn.subst, Tm.subst_subst, Subst.lift_comp]

theorem rsubst_ofRen (r : Rgn S Γ L) (ρ : Ren Γ Δ) : r.subst (Subst.ofRen ρ) = r.ren ρ := by
  induction r generalizing Δ <;>
    simp_all only [Rgn.subst, Rgn.ren, Tm.subst_ofRen, Subst.lift_ofRen]

private theorem rsubst_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    (r.ren ρ).subst σ = r.subst (Subst.renL ρ σ) := by
  induction r generalizing Δ Θ <;>
    simp_all only [Rgn.subst, Rgn.ren, Tm.subst_ren, Subst.lift_renL]

private theorem rren_subst (r : Rgn S Γ L) (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (r.subst σ).ren ρ = r.subst (σ.renR ρ) := by
  induction r generalizing Δ Θ <;>
    simp_all only [Rgn.subst, Rgn.ren, Tm.ren_subst, Subst.lift_renR]

private theorem rsubst_lren (r : Rgn S Γ L) (ρ : Ren L K) (σ : Subst Γ Δ) :
    (r.lren ρ).subst σ = (r.subst σ).lren ρ := by
  induction r generalizing Δ K <;> simp_all only [Rgn.subst, Rgn.lren]

private theorem rsubst₁ (r : Rgn S (A :: Γ) L) (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (r.subst₁ v).subst σ = (r.subst σ.lift).subst₁ (v.subst σ) := by
  simp only [Rgn.subst₁, rsubst_comp, Subst.lift_comp_cons, Subst.cons_comp, Subst.id_comp, Subst.comp_id]

private theorem rwk (r : Rgn S (A :: Γ) L) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := B)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift := by
  simp only [rsubst_ren, rren_subst, ← Subst.lift_renL, ← Subst.lift_renR, Subst.renL_wk_lift]

private theorem rwk₂ (r : Rgn S (B :: A :: Γ) L) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := C)).lift.lift).subst σ.lift.lift.lift =
      (r.subst σ.lift.lift).ren Ren.wk.lift.lift := by
  simp only [rsubst_ren, rren_subst, ← Subst.lift_renL, ← Subst.lift_renR, Subst.renL_wk_lift]

private theorem rwk₁₂ (r : Rgn S (A :: Γ) L) (σ : Subst Γ Δ) :
    (r.ren ((Ren.wk (A := C)).comp (Ren.wk (A := B))).lift).subst σ.lift.lift.lift =
      (r.subst σ.lift).ren (Ren.wk.comp Ren.wk).lift := by
  simp only [rsubst_ren, rren_subst, ← Subst.lift_renL, ← Subst.lift_renR]
  congr 2
  funext D x
  exact Tm.ren_ren _ _ _

private def mapLabels (σ : Subst Γ Δ) (τ : LSubst S Γ L K) : LSubst S Δ L K :=
  fun _ x => (τ x).subst σ.lift

private theorem map_wk (σ : Subst Γ Δ) (τ : LSubst S Γ L K) :
    mapLabels (σ.lift (A := A)) τ.wk = (mapLabels σ τ).wk := by
  funext B x
  exact rwk _ _

private theorem map_up (σ : Subst Γ Δ) (τ : LSubst S Γ L K) (N : Ctx S) :
    mapLabels σ (τ.up N) = (mapLabels σ τ).up N := by
  funext B x
  refine Var.appCases N (motive := fun x => mapLabels σ (τ.up N) x = (mapLabels σ τ).up N x) ?_ ?_ x
  · intro y
    simp only [mapLabels, LSubst.up, Var.appCases_appL, Rgn.subst, Tm.subst, Subst.lift, Tm.up_pure]
  · intro y
    simp only [mapLabels, LSubst.up, Var.appCases_appR, rsubst_lren]

private theorem rsubst_lsubst (r : Rgn S Γ L) (τ : LSubst S Γ L K) (σ : Subst Γ Δ) :
    (r.lsubst τ).subst σ = (r.subst σ).lsubst (mapLabels σ τ) := by
  induction r generalizing K Δ with
  | br => exact rsubst₁ _ _ _
  | let_ | letpair | case | wh => simp_all only [Rgn.lsubst, Rgn.subst, map_wk, map_up]

private theorem map_ext (σ : Subst Γ Δ) (τ : LSubst S Γ N (M ++ L)) :
    mapLabels σ (LSubst.ext M τ) = LSubst.ext M (mapLabels σ τ) := by
  funext B x
  refine Var.appCases N (motive := fun x =>
    mapLabels σ (LSubst.ext M τ) x = LSubst.ext M (mapLabels σ τ) x) ?_ ?_ x
  · intro y
    simp only [mapLabels, LSubst.ext, Var.appCases_appL]
  · intro y
    simp only [mapLabels, LSubst.ext, Var.appCases_appR, Rgn.subst, Tm.subst, Subst.lift, Tm.up_pure]

private theorem map_cfgs (σ : Subst Γ Δ) (W : Blocks S Γ L N) :
    mapLabels σ (cfgs W) = cfgs (mapLabels σ W) := by
  funext B x
  simp only [mapLabels, cfgs, Rgn.subst, Tm.subst, Subst.lift, Tm.up_pure, rwk]

private theorem subst_one (r : Rgn S (A :: Γ) (A :: L)) (σ : Subst Γ Δ) (x : Var [A] B) :
    (Blocks.one r x).subst σ.lift = Blocks.one (r.subst σ.lift) x := by
  cases x with
  | z => rfl
  | s y => nomatch y

theorem region_initial_of_pure (v : Tm S .pure Γ .zero) {r s : Rgn S Γ L}
    (hr : IsPaper r) (hs : IsPaper s) : RegionEq r s := by
  have bind (q : Rgn S Γ L) (hq : IsPaper q) : RegionEq (let_ v (q.ren Ren.wk)) q := by
    have h := RegionEq.step (.let_beta v (q.ren Ren.wk))
      ⟨Fragment.fits_up _ v, hq.ren _⟩ ((hq.ren _).subst _)
    simpa only [Rgn.subst₁, rsubst_ren, Subst.renL_wk_cons, rsubst_id] using h
  exact (bind r hr).symm.trans ((RegionEq.let_congr (a := v) (b := v)
    (.refl _ (Fragment.fits_up _ v)) (.step (.initial .z _ _) (hr.ren _) (hs.ren _))).trans
    (bind s hs))

private theorem region_step_subst {r s : Rgn S Γ L} (h : RegionRule r s)
    (hr : IsPaper r) (hs : IsPaper s) (σ : Subst Γ Δ) : RegionEq (r.subst σ) (s.subst σ) := by
  cases h
  case initial x => exact region_initial_of_pure (σ x) (hr.subst σ) (hs.subst σ)
  all_goals
    refine .step ?_ (hr.subst σ) (hs.subst σ)
    simp only [Rgn.subst, Tm.subst, Subst.lift, Tm.up, rsubst₁, rwk, rwk₂, rwk₁₂,
      Tm.subst_wk, rsubst_lren, rsubst_lsubst, map_cfgs, map_ext, map_wk]
  case let_beta => exact .let_beta _ _
  case let_let => exact .let_let _ _ _
  case let_op => exact .let_op _ _ _
  case let_pop => exact .let_pop _ _ _
  case let_abort => exact .let_abort _ _
  case let_letpair => exact .let_letpair _ _ _
  case let_case => exact .let_case _ _ _ _
  case letpair_pair => exact .letpair_pair _ _ _
  case letpair_bind => exact .letpair_bind _ _
  case case_inl => exact .case_inl _ _ _
  case case_inr => exact .case_inr _ _ _
  case case_bind => exact .case_bind _ _ _
  case cfg_beta₁ => exact .cfg_beta₁ _ _ _
  case cfg_beta₂ => exact .cfg_beta₂ _ _ _
  case cfg_eta => exact .cfg_eta _ _
  case codiag r w => exact .codiag _ (mapLabels σ w)
  case dinat r u t => exact .dinat _ (mapLabels σ u) (mapLabels σ t)

theorem region_subst {r s : Rgn S Γ L} (h : RegionEq r s) (σ : Subst Γ Δ) :
    RegionEq (r.subst σ) (s.subst σ) := by
  induction h generalizing Δ with
  | step h hr hs => exact region_step_subst h hr hs σ
  | refl r hr => exact .refl _ (hr.subst σ)
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih ik => exact (ih σ).trans (ik σ)
  | let_congr he _ ih =>
    refine .let_congr ?_ (ih σ.lift)
    simpa only [widen_subst] using he.subst σ
  | letpair_congr he _ ih =>
    refine .letpair_congr ?_ (ih σ.lift.lift)
    simpa only [widen_subst] using he.subst σ
  | case_congr he _ _ il ir =>
    refine .case_congr ?_ (il σ.lift) (ir σ.lift)
    simpa only [widen_subst] using he.subst σ
  | wh_congr _ _ ih iw =>
    exact .wh_congr (ih σ) (fun _ x => iw x σ.lift)
  | uni e s t r hr hs ht _ ih =>
    have k := ih σ.lift
    simp only [Rgn.subst, rwk, rsubst_lren, subst_one, Tm.subst_wk₁] at k ⊢
    exact .uni _ _ _ _ (hr.subst σ) (hs.subst σ.lift) (ht.subst σ.lift) k

end SSA.LexEquations.Proofs
