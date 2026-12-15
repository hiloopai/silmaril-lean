module

public import Silmaril.SSA.Krishnaswami.Lex.Bekic.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Bekic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm

namespace LEqv

variable {Γ : Ctx S} {K N N₁ N₂ : Ctx S} {Q L₀ : S.LTy}

theorem proof_rstr_assocInv_cat (s : Lbl S Γ L₀ (lty K)) (t₁ : Lbl S Γ L₀ (lty N₁)) :
    (N₂ : Ctx S) → (t₂ : Lbl S Γ L₀ (lty N₂)) →
    LEqv (rstr (Ren.assocInv N₂) (cat (N₂ ++ N₁) s (cat N₂ t₁ t₂)))
      (cat N₂ (cat N₁ s t₁) t₂)
  | [], _ => rstr_id _ _
  | _ :: N₂, t₂ => by
      simp only [Ren.assocInv, rstr_lift, cat]
      refine .pair_congr ?_ ((LEqv.snd_pair _ _).trans (LEqv.snd_pair _ _))
      refine LEqv.trans (rstr_congr _ ((LEqv.fst_pair _ _).trans ?_))
        (proof_rstr_assocInv_cat s t₁ N₂ (fst t₂))
      exact cat_congr _ (.refl _) (LEqv.fst_pair _ _)

theorem proof_whFix_bekic
    (w₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Reg S (A :: Γ) (lty (N₂ ++ (N₁ ++ K))))
    (w₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Reg S (A :: Γ) (lty (N₂ ++ (N₁ ++ K))))
    (w : ∀ ⦃A : S.Ty⦄, Var (N₂ ++ N₁) A → Reg S (A :: Γ) (lty ((N₂ ++ N₁) ++ K)))
    (hw₂ : ∀ ⦃A : S.Ty⦄ (y : Var N₂ A),
      LEqv (w y.appL) ((w₂ y).ssubst (rstr (Ren.assocInv N₂) .stoup)))
    (hw₁ : ∀ ⦃A : S.Ty⦄ (x : Var N₁ A),
      LEqv (w (Var.appR N₂ x)) ((w₁ x).ssubst (rstr (Ren.assocInv N₂) .stoup))) :
    LEqv (whFix (N₂ ++ N₁) w)
      (cat N₂ (whFix N₁ fun _ x => (w₁ x).ssubst (cat N₂ .stoup (whFix N₂ w₂)).wk)
        ((whFix N₂ w₂).ssubst
          (cat N₁ .stoup (whFix N₁ fun _ x => (w₁ x).ssubst (cat N₂ .stoup (whFix N₂ w₂)).wk)))) := by
  let F₂ : Lbl S Γ (lty (N₁ ++ K)) (lty N₂) := whFix N₂ w₂
  let F₁ : Lbl S Γ (lty K) (lty N₁) := whFix N₁ fun _ x => (w₁ x).ssubst (cat N₂ .stoup F₂).wk
  let c : Lbl S Γ (.prod (.prod (lty K) (lty N₁)) (lty N₂)) (lty (N₂ ++ (N₁ ++ K))) :=
    cat N₂ (cat N₁ (fst (fst stoup)) (snd (fst stoup))) (snd stoup)
  let q : Lbl S Γ (.prod (lty K) (lty N₁)) (lty (N₁ ++ K)) := cat N₁ (fst stoup) (snd stoup)
  let t := lamRcd N₁ w₁ c
  let u := lamRcd N₂ w₂ c
  have hB := fix_bekic .stoup t u
  -- n
  have hn : LEqv (bekicN u) (F₂.ssubst q) := by
    have hnat := LEqv.fix_nat (.stoup : Lbl S Γ (.prod (lty K) (lty N₁)) _) q (whBody N₂ w₂)
    rw [LTm.ssubst_stoup] at hnat
    refine LEqv.trans (LEqv.fix_congr (.refl _) ?_) hnat.symm
    refine (whBody_ssubst_pair w₂ _ _).symm.trans (.of_eq ?_)
    simp only [q, cat_ssubst, LTm.ssubst]
  -- m
  have hm : LEqv (bekicM .stoup t u) F₁ := by
    refine LEqv.fix_congr (.refl _) (LEqv.trans ?_ (whBody_comp w₁ (cat N₂ .stoup F₂)).symm)
    simp only [t, lamRcd_ssubst]
    refine lamRcd_congr w₁ ?_
    simp only [c, cat_ssubst, LTm.ssubst]
    exact cat_congr N₂ (cat_congr N₁ (by lab_beta) (by lab_beta)) ((LEqv.snd_pair _ _).trans hn)
  -- the second component
  have hn' : LEqv (fix (pair stoup (bekicM .stoup t u)) u) (F₂.ssubst (cat N₁ .stoup F₁)) := by
    have h := hn.ssubst_left (pair stoup (bekicM .stoup t u))
    rw [LTm.ssubst_ssubst] at h
    refine h.trans (ssubst_right F₂ ?_)
    simp only [q, cat_ssubst, LTm.ssubst]
    exact cat_congr N₁ (LEqv.fst_pair _ _) ((LEqv.snd_pair _ _).trans hm)
  -- the presentation
  let c' : Lbl S Γ (.prod (lty K) (.prod (lty N₁) (lty N₂))) (lty (N₂ ++ (N₁ ++ K))) :=
    cat N₂ (cat N₁ (fst stoup) (fst (snd stoup))) (snd (snd stoup))
  have hc : LEqv (c.ssubst assocL) c' := by
    simp only [c, cat_ssubst, LTm.ssubst]
    exact cat_congr N₂ (cat_congr N₁ (by lab_beta) (by lab_beta)) (by lab_beta)
  let h : Lbl S Γ (.prod (lty N₁) (lty N₂)) (lty (N₂ ++ N₁)) := cat N₂ (fst stoup) (snd stoup)
  let T := pair (t.ssubst assocL) (u.ssubst assocL)
  have he : LEqv ((rstr (Ren.assocInv N₂) (.stoup : Lbl S Γ (lty ((N₂ ++ N₁) ++ K)) _)).ssubst
      (cat (N₂ ++ N₁) (fst stoup) (h.ssubst (snd stoup)))) c' := by
    simp only [h, rstr_ssubst, cat_ssubst, LTm.ssubst]
    exact proof_rstr_assocInv_cat _ _ N₂ _
  have hP := whFix_pres w h (Pure.cat N₂ (.fst .stoup) (.snd .stoup)) T (fun A z => by
    have hside : ∀ (b : Reg S (A :: Γ) (lty (N₂ ++ (N₁ ++ K)))),
        LEqv ((b.ssubst (rstr (Ren.assocInv N₂) .stoup)).ssubst
          (cat (N₂ ++ N₁) (fst stoup) (h.ssubst (snd stoup))).wk) (b.ssubst c'.wk) := fun b => by
      rw [LTm.ssubst_ssubst]
      refine ssubst_right b ?_
      have := he.ren (Ren.wk (A := A))
      simpa only [LTm.wk, ren_ssubst, rstr_ren, LTm.ren] using this
    refine Var.appCases N₂ (motive := fun z => LEqv (proj z (h.ssubst T))
      (.lam ((w z).ssubst (cat (N₂ ++ N₁) (fst stoup) (h.ssubst (snd stoup))).wk))) ?_ ?_ z
    · intro y
      refine LEqv.trans ?_ (.lam_congr (((hw₂ y).ssubst_left _).trans (hside _)).symm)
      simp only [h, T, cat_ssubst, LTm.ssubst]
      refine (proj_cat_appL y _ _).trans ?_
      refine (proj_congr y ((LEqv.snd_pair _ _).trans ?_)).trans (proj_lamRcd w₂ c' y)
      simp only [u, lamRcd_ssubst]
      exact lamRcd_congr w₂ hc
    · intro x
      refine LEqv.trans ?_ (.lam_congr (((hw₁ x).ssubst_left _).trans (hside _)).symm)
      simp only [h, T, cat_ssubst, LTm.ssubst]
      refine (proj_cat_appR N₂ x _ _).trans ?_
      refine (proj_congr x ((LEqv.fst_pair _ _).trans ?_)).trans (proj_lamRcd w₁ c' x)
      simp only [t, lamRcd_ssubst]
      exact lamRcd_congr w₁ hc)
  refine hP.trans ?_
  simp only [h, cat_ssubst, LTm.ssubst]
  exact cat_congr N₂ ((LEqv.fst_of_pair hB).trans hm) ((LEqv.snd_of_pair hB).trans hn')

end LEqv

end SSA
