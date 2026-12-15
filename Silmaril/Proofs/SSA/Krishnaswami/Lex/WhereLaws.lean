module

public import Silmaril.SSA.Krishnaswami.Lex.WhereLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/WhereLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace LEqv

variable {Γ : Ctx S} {K N N' N₁ N₂ : Ctx S} {L₀ : S.LTy}

theorem proof_rstr_appMap_cat (π : Ren N N') (a : Lbl S Γ L₀ (lty K)) (b : Lbl S Γ L₀ (lty N')) :
    LEqv (rstr (Ren.appMap K π) (cat N' a b)) (cat N a (rstr π b)) :=
  eq_cat N
    (fun _ x => by
      refine (proj_rstr _ _ _).trans ?_
      rw [Ren.appMap_appL]
      exact (proj_cat_appL _ a b).trans (proj_rstr π b x).symm)
    (fun _ x => by
      refine (proj_rstr _ _ _).trans ?_
      rw [Ren.appMap_appR]
      exact proj_cat_appR N' x a b)

theorem proof_rstr_rstr_cancel (π : Ren N' N) (π' : Ren N N')
    (hπ : ∀ ⦃A : S.Ty⦄ (x : Var N A), π (π' x) = x) (b : Lbl S Γ L₀ (lty N)) :
    LEqv (rstr π' (rstr π b)) b :=
  rcd_ext N fun _ x =>
    (proj_rstr π' _ x).trans ((proj_rstr π b (π' x)).trans (.of_eq (by rw [hπ])))

theorem proof_whFix_perm (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (w' : ∀ ⦃A : S.Ty⦄, Var N' A → Reg S (A :: Γ) (lty (N' ++ K)))
    (π : Ren N' N) (π' : Ren N N') (hπ : ∀ ⦃A : S.Ty⦄ (x : Var N A), π (π' x) = x)
    (hw : ∀ ⦃A : S.Ty⦄ (x : Var N' A),
      LEqv (w' x) ((w (π x)).ssubst (rstr (Ren.appMap K π') .stoup))) :
    LEqv (whFix N' w') (rstr π (whFix N w)) := by
  have h := whFix_pres w' (rstr π .stoup) (Pure.rstr π .stoup) (whBody N w) (fun A x => by
    rw [rstr_ssubst, LTm.stoup_ssubst]
    refine (proj_rstr π _ x).trans ((proj_whBody w (π x)).trans (.lam_congr ?_))
    refine LEqv.symm (((hw x).ssubst_left _).trans ?_)
    rw [LTm.ssubst_ssubst]
    refine ssubst_right _ ?_
    simp only [rstr_ssubst, LTm.stoup_ssubst, LTm.wk, cat_ren, rstr_ren, LTm.ren]
    exact (proof_rstr_appMap_cat π' _ _).trans (cat_congr N (.refl _) (proof_rstr_rstr_cancel π π' hπ _)))
  rw [rstr_ssubst, LTm.stoup_ssubst] at h
  exact h

theorem proof_whFix_dc1
    (w₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Reg S (A :: Γ) (lty (N₁ ++ K)))
    (w₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Reg S (A :: Γ) (lty (N₂ ++ (N₁ ++ K))))
    (w : ∀ ⦃A : S.Ty⦄, Var (N₂ ++ N₁) A → Reg S (A :: Γ) (lty ((N₂ ++ N₁) ++ K)))
    (hw₂ : ∀ ⦃A : S.Ty⦄ (y : Var N₂ A),
      LEqv (w y.appL) ((w₂ y).ssubst (rstr (Ren.assocInv N₂) .stoup)))
    (hw₁ : ∀ ⦃A : S.Ty⦄ (x : Var N₁ A),
      LEqv (w (Var.appR N₂ x))
        (((w₁ x).ssubst (rstr (Ren.appR N₂) .stoup)).ssubst (rstr (Ren.assocInv N₂) .stoup))) :
    LEqv (rstr (Ren.appR N₂) (whFix (N₂ ++ N₁) w)) (whFix N₁ w₁) := by
  refine (rstr_congr _ (whFix_bekic (fun _ x => (w₁ x).ssubst (rstr (Ren.appR N₂) .stoup)) w₂ w
    hw₂ hw₁)).trans ((rstr_appR_cat _ _).trans (whFix_congr fun A x => ?_))
  rw [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
  simp only [LTm.wk, cat_ren, LTm.ren]
  exact (ssubst_right _ (rstr_appR_cat _ _)).trans (.of_eq (LTm.ssubst_stoup _))

end LEqv

namespace Rgn

variable {Γ : Ctx S} {L N N' N₁ N₂ : Ctx S}

theorem proof_wh_let {ε : Eff} {A : S.Ty} (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) (N ++ L))
    (W : Blocks S Γ L N) :
    Eqv (wh N (let_ a r) W) (let_ a (wh N r fun _ x => (W x).ren Ren.wk.lift)) := by
  refine (tr_wh _ _ _).trans ?_
  simp only [tr, Tm.C, Cren_ssubst]
  refine Cren_congr a _ (LEqv.symm ((LEqv.slet_beta _ _).trans (.of_eq ?_)))
  simp only [tr_ren, LTm.wk, cat_ren, LTm.ren, whFix_ren]

theorem proof_wh_letpair {ε : Eff} {A B : S.Ty} (e : Tm S ε Γ (.prod A B))
    (r : Rgn S (B :: A :: Γ) (N ++ L)) (W : Blocks S Γ L N) :
    Eqv (wh N (letpair e r) W)
      (letpair e (wh N r fun _ x => (W x).ren (Ren.wk.comp Ren.wk).lift)) := by
  refine (tr_wh _ _ _).trans ?_
  simp only [tr, Tm.C, Cren_ssubst, LTm.ssubst, LTm.ren]
  refine Cren_congr e _ (.letpair_congr (.refl _)
    (LEqv.symm ((LEqv.slet_beta _ _).trans (.of_eq ?_))))
  simp only [tr_ren, LTm.wk, cat_ren, LTm.ren, whFix_ren, LTm.ren_ren, ← Ren.lift_comp]
  rfl

theorem proof_wh_case {ε : Eff} {A B : S.Ty} (e : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) (N ++ L))
    (s : Rgn S (B :: Γ) (N ++ L)) (W : Blocks S Γ L N) :
    Eqv (wh N (case e r s) W)
      (case e (wh N r fun _ x => (W x).ren Ren.wk.lift)
        (wh N s fun _ x => (W x).ren Ren.wk.lift)) := by
  refine (tr_wh _ _ _).trans ?_
  simp only [tr, Tm.C, Cren_ssubst, LTm.ssubst, LTm.ren]
  refine Cren_congr e _ (.case_congr (.refl _)
    (LEqv.symm ((LEqv.slet_beta _ _).trans (.of_eq ?_)))
    (LEqv.symm ((LEqv.slet_beta _ _).trans (.of_eq ?_))))
  · simp only [tr_ren, LTm.wk, cat_ren, LTm.ren, whFix_ren, LTm.ren_ren, ← Ren.lift_comp,
      Ren.wk_comp_lift]
  · simp only [tr_ren, LTm.wk, cat_ren, LTm.ren, whFix_ren, LTm.ren_ren, ← Ren.lift_comp,
      Ren.wk_comp_lift]

theorem proof_wh_perm (π : Ren N' N) (π' : Ren N N') (hπ : ∀ ⦃A : S.Ty⦄ (x : Var N A), π (π' x) = x)
    (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) :
    Eqv (wh N' (r.lren (Ren.appMap L π')) fun _ x => (W (π x)).lren (Ren.appMap L π'))
      (wh N r W) := by
  have hF := LEqv.proof_whFix_perm (fun _ x => (W x).tr)
    (fun _ x => ((W (π x)).lren (Ren.appMap L π')).tr) π π' hπ (fun _ x => tr_lren _ _)
  refine (tr_wh _ _ _).trans (LEqv.trans (((tr_lren r _).ssubst_left _).trans ?_)
    (tr_wh N r W).symm)
  rw [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
  exact LEqv.ssubst_right _ ((LEqv.proof_rstr_appMap_cat π' _ _).trans (LEqv.cat_congr N (.refl _)
    ((LEqv.rstr_congr π' hF).trans (LEqv.proof_rstr_rstr_cancel π π' hπ _))))

end Rgn

end SSA
