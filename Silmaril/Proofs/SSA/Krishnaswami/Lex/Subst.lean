module

public import Silmaril.SSA.Krishnaswami.Lex.Subst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Subst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {K K' L N : Ctx S}

theorem proof_tr_subst (r : Rgn S Γ L) (σ : Subst Γ Δ) : LEqv (r.subst σ).tr (r.tr.subst σ) := by
  induction r generalizing Δ with
  | br x a => simp only [subst, tr, LTm.subst, proj_subst]; exact .refl _
  | let_ a r ih =>
      simp only [subst, tr]
      exact (Cren_congr _ _ (ih _)).trans (C_subst a σ r.tr).symm
  | @letpair ε Γ L A B e r ih =>
      simp only [subst, tr]
      refine LEqv.trans (Cren_congr _ _ ?_) (C_subst e σ _).symm
      simp only [LTm.subst, subst_lift_lift_ren_wk, Tm.subst, Subst.lift, Tm.up]
      exact .letpair_congr (.refl _) ((ih _).ren _)
  | @case ε Γ L A B e r s ihr ihs =>
      simp only [subst, tr]
      refine LEqv.trans (Cren_congr _ _ ?_) (C_subst e σ _).symm
      simp only [LTm.subst, subst_lift_ren_wk, Tm.subst, Subst.lift, Tm.up]
      exact .case_congr (.refl _) ((ihr _).ren _) ((ihs _).ren _)
  | wh N r W ihr ihW =>
      simp only [subst, tr, LTm.subst, cat_subst, whFix_subst]
      exact .slet_congr (LEqv.cat_congr N (.refl _) (LEqv.whFix_congr fun _ x => ihW x _))
        (ihr _)

theorem proof_tr_subst₁ {A : S.Ty} (r : Rgn S (A :: Γ) L) (a : Tm S .pure Γ A) :
    LEqv (r.subst₁ a).tr (r.tr.subst₁ a) :=
  proof_tr_subst r _

namespace LSubst

theorem proof_tr_wk {B : S.Ty} (σ : LSubst S Γ K K') : (σ.wk (B := B)).tr = σ.tr.wk := by
  simp only [tr, wk, LTm.wk, rcd_ren, LTm.ren, tr_ren]

end LSubst

theorem LSubst.proof_tr_up (N : Ctx S) (σ : LSubst S Γ K K') :
    LEqv (σ.up N).tr (liftRcd N σ.tr) :=
  LEqv.eq_cat N
    (fun A x => by
      refine (LEqv.proj_rcd _ _).trans (LEqv.trans ?_ (LEqv.proj_rstr Ren.appL _ x).symm)
      simp only [LSubst.up, Var.appCases_appL, Rgn.tr, Ren.appL]
      have h := LEqv.arr_eta (proj x.appL (.stoup : Lbl S Γ (lty (N ++ K')) _))
      simpa only [LTm.wk, proj_ren, LTm.ren] using h)
    (fun A x => by
      refine (LEqv.proj_rcd _ _).trans ?_
      simp only [LSubst.up, Var.appCases_appR]
      refine (LEqv.lam_congr (tr_lren _ _)).trans (LEqv.symm ?_)
      rw [← proj_ssubst]
      refine ((LEqv.proj_rcd x _).ssubst_left _).trans (.of_eq ?_)
      simp only [LTm.ssubst, LTm.wk, rstr_ren, LTm.ren])

theorem proof_tr_lsubst (r : Rgn S Γ K) (σ : LSubst S Γ K K') :
    LEqv (r.lsubst σ).tr (r.tr.ssubst σ.tr) := by
  induction r generalizing K' with
  | br x a =>
      simp only [lsubst, tr, LTm.ssubst, proj_ssubst]
      exact (proof_tr_subst₁ _ a).trans
        ((LEqv.app_congr (LEqv.proj_rcd x _) (.refl a)).trans (LEqv.arr_beta _ _)).symm
  | let_ a r ih =>
      simp only [lsubst, tr, Tm.C, Cren_ssubst]
      refine Cren_congr a _ ?_
      have h := ih σ.wk
      rwa [LSubst.proof_tr_wk] at h
  | @letpair ε Γ L A B e r ih =>
      simp only [lsubst, tr, Tm.C, Cren_ssubst, LTm.ssubst]
      refine Cren_congr e _ (.letpair_congr (.refl _) ?_)
      have h := (ih σ.wk.wk).ren (Ren.wk (A := .prod A B)).lift.lift
      rw [LSubst.proof_tr_wk, LSubst.proof_tr_wk, ren_ssubst] at h
      simp only [LTm.wk, LTm.ren_ren] at h ⊢
      exact h
  | @case ε Γ L A B e r s ihr ihs =>
      simp only [lsubst, tr, Tm.C, Cren_ssubst, LTm.ssubst]
      refine Cren_congr e _ (.case_congr (.refl _) ?_ ?_)
      · have h := (ihr σ.wk).ren (Ren.wk (A := .sum A B)).lift
        rw [LSubst.proof_tr_wk, ren_ssubst] at h
        simp only [LTm.wk, LTm.ren_ren] at h ⊢
        exact h
      · have h := (ihs σ.wk).ren (Ren.wk (A := .sum A B)).lift
        rw [LSubst.proof_tr_wk, ren_ssubst] at h
        simp only [LTm.wk, LTm.ren_ren] at h ⊢
        exact h
  | @wh Γ L N r W ihr ihW =>
      refine LEqv.trans ?_ (LEqv.wh_ssubst (fun _ x => (W x).tr) r.tr σ.tr)
      simp only [lsubst, tr]
      refine .slet_congr (LEqv.cat_congr N (.refl _) (LEqv.whFix_congr fun A x => ?_)) ?_
      · refine (ihW x _).trans (LEqv.ssubst_right _ ?_)
        rw [LSubst.proof_tr_wk]
        exact (LSubst.proof_tr_up N σ).wk
      · exact (ihr _).trans (LEqv.ssubst_right _ (LSubst.proof_tr_up N σ))

end Rgn

end SSA
