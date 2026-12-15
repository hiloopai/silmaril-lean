module

public import Silmaril.SSA.Krishnaswami.Lex.RulesFix.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/RulesFix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace LEqv

variable {Γ : Ctx S} {K N M : Ctx S}

theorem proof_whFix_codiag (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ (N ++ K)))) :
    LEqv (whFix N fun _ x => .app (proj x (whFix N w)).wk (.var .z))
      (whFix N fun _ y => (w y).ssubst (rstr (Ren.contr N) .stoup)) := by
  let c : Lbl S Γ (.prod (lty K) (lty N)) (lty (N ++ K)) := cat N (.fst .stoup) (.snd .stoup)
  -- the body of the outer block is `F_in[fst k ⋆ snd k / k₁']`
  have hbody : LEqv (whBody N fun _ x => .app (proj x (whFix N w)).wk (.var .z))
      ((whFix N w).ssubst c) := by
    refine LEqv.symm (eq_rcd N fun A x => ?_)
    refine LEqv.symm ((LEqv.lam_congr (LEqv.slet_beta _ _)).trans ?_)
    have h := LEqv.arr_eta (proj x ((whFix N w).ssubst c))
    have e : (LTm.app (proj x (whFix N w)).wk (.var .z)).ssubst
        (cat N (.fst .stoup) (.snd .stoup)) = .app (proj x ((whFix N w).ssubst c)).wk (.var .z) := by
      simp only [c, LTm.ssubst, ← proj_ssubst, wk_ssubst, LTm.wk, cat_ren, LTm.ren]
    rw [e]; exact h
  -- fix-nat
  have hnat := LEqv.fix_nat (.stoup : Lbl S Γ (.prod (lty K) (lty N)) _) c (whBody N w)
  rw [LTm.ssubst_stoup] at hnat
  -- fix-diag
  have hdiag := LEqv.fix_diag (.stoup : Lbl S Γ (lty K) _)
    ((whBody N w).ssubst (pair (c.ssubst (fst stoup)) (snd stoup)))
  refine (LEqv.fix_congr (.refl _) (hbody.trans hnat)).trans (hdiag.trans ?_)
  refine LEqv.fix_congr (.refl _) ?_
  rw [LTm.ssubst_ssubst]
  simp only [LTm.ssubst, LTm.ssubst_ssubst]
  refine LEqv.trans (ssubst_right _ (.pair_congr
    ((ssubst_right c (LEqv.fst_pair _ _)).trans (.of_eq (LTm.ssubst_stoup c)))
    (LEqv.snd_pair _ _))) ?_
  have e2 : (whBody N fun A (y : Var N A) => (w y).ssubst
        (rstr (Ren.contr N) (.stoup : Lbl S Γ (lty (N ++ K)) _)).wk) =
      whBody N fun _ y => (w y).ssubst (rstr (Ren.contr N) .stoup) := by
    simp only [LTm.wk, rstr_ren, LTm.ren]
  refine (whBody_ssubst_pair w c (snd stoup)).trans
    (LEqv.trans (lamRcd_congr w (LEqv.symm ?_))
      ((whBody_comp w (rstr (Ren.contr N) .stoup)).symm.trans (.of_eq e2)))
  rw [rstr_ssubst, LTm.stoup_ssubst]
  refine eq_cat N (fun A y => ?_) (fun A z => ?_)
  · refine (proj_rstr _ _ _).trans ?_
    rw [Ren.contr_appL]
    exact proj_cat_appL y _ _
  · refine (proj_rstr _ _ _).trans ?_
    rw [Ren.contr_appR]
    exact .refl _

theorem proof_rcd_lam_ssubst {Q L₀ : S.LTy} (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) Q)
    (θ : Lbl S Γ L₀ Q) : (rcd N fun _ x => .lam (w x)).ssubst θ = lamRcd N w θ := by
  simp only [lamRcd, rcd_ssubst, LTm.ssubst]

theorem proof_whFix_dinat_aux (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (M ++ K)))
    (v : ∀ ⦃B : S.Ty⦄, Var M B → Reg S (B :: Γ) (lty (N ++ K))) :
    LEqv (whFix N fun _ x => (w x).ssubst
        (cat M (rstr (Ren.appR N) .stoup) (rcd M fun _ y => .lam (v y))).wk)
      (fix stoup ((lamRcd N w (cat M (fst stoup) (snd stoup))).ssubst
        (pair (fst stoup) (lamRcd M v (cat N (fst stoup) (snd stoup)))))) := by
  refine LEqv.fix_congr (.refl _) ((whBody_comp w _).trans ?_)
  rw [lamRcd_ssubst]
  refine lamRcd_congr w ?_
  simp only [cat_ssubst, rstr_ssubst, LTm.ssubst]
  refine cat_congr M ((rstr_appR_cat _ _).trans (LEqv.fst_pair _ _).symm)
    (LEqv.trans (.of_eq ?_) (LEqv.snd_pair _ _).symm)
  simp only [lamRcd, rcd_ssubst, LTm.ssubst]

theorem proof_whFix_dinat (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (M ++ K)))
    (v : ∀ ⦃B : S.Ty⦄, Var M B → Reg S (B :: Γ) (lty (N ++ K))) :
    LEqv (whFix N fun _ x => (w x).ssubst
        (cat M (rstr (Ren.appR N) .stoup) (rcd M fun _ y => .lam (v y))).wk)
      ((rcd N fun _ x => .lam (w x)).ssubst (cat M .stoup (whFix M fun _ y => (v y).ssubst
        (cat N (rstr (Ren.appR M) .stoup) (rcd N fun _ x => .lam (w x))).wk))) := by
  refine (proof_whFix_dinat_aux w v).trans ((fix_dinat stoup _ _).trans ?_)
  rw [lamRcd_ssubst, proof_rcd_lam_ssubst]
  refine lamRcd_congr w ?_
  simp only [cat_ssubst, LTm.ssubst]
  exact cat_congr M (LEqv.fst_pair _ _) ((LEqv.snd_pair _ _).trans (proof_whFix_dinat_aux v w).symm)

end LEqv

namespace Rgn

variable {Γ : Ctx S} {L N M : Ctx S}

theorem proof_codiag (r : Rgn S Γ (N ++ L))
    (s : ∀ ⦃B : S.Ty⦄, Var N B → Rgn S (B :: Γ) (N ++ (N ++ L))) :
    Eqv (wh N r fun _ x => wh N (br x.appL (.var .z)) fun _ y => (s y).ren Ren.wk.lift)
      (wh N r fun _ y => (s y).lren (Ren.contr N)) := by
  refine .slet_congr (LEqv.cat_congr N (.refl _) ?_) (.refl _)
  refine LEqv.trans (LEqv.whFix_congr fun A x => ?_)
    ((LEqv.proof_whFix_codiag fun _ y => (s y).tr).trans
      (LEqv.whFix_congr fun _ y => (tr_lren (s y) _).symm))
  refine (tr_wh _ _ _).trans ?_
  simp only [tr, LTm.ssubst, proj_ssubst, tr_ren, ← whFix_ren, LTm.wk, proj_ren]
  exact .app_congr (LEqv.proj_cat_appL x _ _) (.refl _)

theorem LSubst.proof_tr_ext (M : Ctx S) (σ : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (M ++ L)) :
    LEqv (LSubst.ext M σ).tr
      (cat N (rstr (Ren.appR M) .stoup) (rcd N fun _ x => .lam (σ x).tr)) :=
  LEqv.eq_cat N
    (fun A x => by
      refine (LEqv.proj_rcd _ _).trans (LEqv.trans (.of_eq ?_) (LEqv.proj_rcd x _).symm)
      simp only [LSubst.ext, Var.appCases_appL])
    (fun A κ => by
      refine (LEqv.proj_rcd _ _).trans (LEqv.trans ?_ (LEqv.proj_rstr (Ren.appR M) _ κ).symm)
      simp only [LSubst.ext, Var.appCases_appR, Rgn.tr, Ren.appR]
      have h := LEqv.arr_eta (proj (Var.appR M κ) (.stoup : Lbl S Γ (lty (M ++ L)) _))
      simpa only [LTm.wk, proj_ren, LTm.ren] using h)

theorem proof_dinat_blocks (σ : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (M ++ L))
    (t : ∀ ⦃B : S.Ty⦄, Var M B → Rgn S (B :: Γ) (N ++ L)) :
    LEqv (whFix M fun _ y => ((t y).lsubst (LSubst.ext M σ).wk).tr)
      (whFix M fun _ y => (t y).tr.ssubst
        (cat N (rstr (Ren.appR M) .stoup) (rcd N fun _ x => .lam (σ x).tr)).wk) :=
  LEqv.whFix_congr fun B y => (tr_lsubst _ _).trans (LEqv.ssubst_right _ (by
    rw [LSubst.tr_wk]; exact (LSubst.proof_tr_ext M σ).wk))

theorem proof_dinat (r : Rgn S Γ (N ++ L)) (σ : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (M ++ L))
    (t : ∀ ⦃B : S.Ty⦄, Var M B → Rgn S (B :: Γ) (N ++ L)) :
    Eqv (wh M (r.lsubst (LSubst.ext M σ)) fun _ y => (t y).lsubst (LSubst.ext M σ).wk)
      (wh N r fun _ x => (σ x).lsubst (LSubst.ext N t).wk) := by
  refine (tr_wh _ _ _).trans (LEqv.trans ?_ (tr_wh _ _ _).symm)
  refine ((tr_lsubst r _).ssubst_left _).trans ?_
  rw [LTm.ssubst_ssubst]
  refine LEqv.ssubst_right _ (((LSubst.proof_tr_ext M σ).ssubst_left _).trans ?_)
  simp only [cat_ssubst, rstr_ssubst, LTm.stoup_ssubst]
  refine LEqv.cat_congr N (LEqv.rstr_appR_cat _ _) ?_
  refine LEqv.trans (LEqv.ssubst_right _ (LEqv.cat_congr M (.refl _) (proof_dinat_blocks σ t))) ?_
  exact ((proof_dinat_blocks t σ).trans
    (LEqv.proof_whFix_dinat (fun _ x => (σ x).tr) (fun _ y => (t y).tr))).symm

end Rgn

end SSA
