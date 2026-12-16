module

public import Silmaril.SSA.SSAReorder.Lexical.Defs

/-! Neel Krishnaswami's alternative proof of (DC1) by presentation and dead projection. -/

public section

namespace SSA.LEqv.Proofs

open LTm

variable {S : Sig} {Γ K M N : Ctx S}

/-- (Pres) presents the joint fix by a pair. (Dead) determines the first
component. There is no hypothesis at all on the second group's blocks. -/
theorem whFix_split_dead
    (v : ∀ ⦃A : S.Ty⦄, Var M A → Reg S (A :: Γ) (lty (M ++ K)))
    (w : ∀ ⦃A : S.Ty⦄, Var (N ++ M) A → Reg S (A :: Γ) (lty ((N ++ M) ++ K)))
    (hv : ∀ ⦃A : S.Ty⦄ (x : Var M A),
      LEqv (w (Var.appR N x))
        (((v x).ssubst (rstr (Ren.appR N) .stoup)).ssubst (rstr (Ren.assocInv N) .stoup))) :
    ∃ d : Lbl S Γ (lty K) (lty N), LEqv (whFix (N ++ M) w) (cat N (whFix M v) d) := by
  let P : S.LTy := .prod (lty M) (lty N)
  let h : Lbl S Γ P (lty (N ++ M)) := cat N (fst stoup) (snd stoup)
  let θ : Lbl S Γ (.prod (lty K) P) (lty ((N ++ M) ++ K)) :=
    cat (N ++ M) (fst stoup) (h.ssubst (snd stoup))
  let u := lamRcd N (fun _ y => w y.appL) θ
  let t := whBody M v
  let T := pair (dropR t) u
  have restrict : LEqv (rstr (Ren.appR N) (rstr (Ren.assocInv N) θ))
      (cat M (fst stoup) (fst (snd stoup))) := by
    simp only [θ, h, cat_ssubst, LTm.ssubst]
    exact (rstr_congr _ (rstr_assocInv_cat _ _ N _)).trans (rstr_appR_cat _ _)
  have body : ∀ ⦃A : S.Ty⦄ (z : Var (N ++ M) A),
      LEqv (proj z (h.ssubst T)) (.lam ((w z).ssubst θ.wk)) := by
    intro A z
    simp only [h, cat_ssubst, LTm.ssubst]
    refine Var.appCases N (motive := fun z =>
      LEqv (proj z (cat N (fst T) (snd T))) (.lam ((w z).ssubst θ.wk))) ?_ ?_ z
    · intro y
      exact (proj_cat_appL y _ _).trans
        ((proj_congr y (snd_pair _ _)).trans (proj_lamRcd (fun _ y => w y.appL) θ y))
    · intro x
      refine (proj_cat_appR N x _ _).trans ((proj_congr x (fst_pair _ _)).trans
        ((proj_whBody_ssubst v (fst stoup) (fst (snd stoup)) x).trans (.lam_congr ?_)))
      refine (((hv x).ssubst_left θ.wk).trans ?_).symm
      simp only [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
      apply ssubst_right
      simpa only [LTm.wk, rstr_ren] using restrict.wk (B := A)
  have hp := whFix_pres w h (Pure.cat N (.fst .stoup) (.snd .stoup)) T body
  refine ⟨snd (fix stoup T), hp.trans ?_⟩
  simp only [h, cat_ssubst, LTm.ssubst]
  exact cat_congr N (fix_dead .stoup t u) (.refl _)

/-- (DC1) Restriction to the retained blocks by (Pres) and (Dead). -/
theorem whFix_dc1_of_dead
    (v : ∀ ⦃A : S.Ty⦄, Var M A → Reg S (A :: Γ) (lty (M ++ K)))
    (w : ∀ ⦃A : S.Ty⦄, Var (N ++ M) A → Reg S (A :: Γ) (lty ((N ++ M) ++ K)))
    (hv : ∀ ⦃A : S.Ty⦄ (x : Var M A),
      LEqv (w (Var.appR N x))
        (((v x).ssubst (rstr (Ren.appR N) .stoup)).ssubst (rstr (Ren.assocInv N) .stoup))) :
    LEqv (rstr (Ren.appR N) (whFix (N ++ M) w)) (whFix M v) := by
  obtain ⟨d, hd⟩ := whFix_split_dead v w hv
  exact (rstr_congr _ hd).trans (rstr_appR_cat _ d)

end SSA.LEqv.Proofs

namespace SSA.Rgn.Proofs

open LTm

variable {S : Sig} {Γ L M N : Ctx S}

/-- (DC1) Drop the unused group N without solving its recursive subsystem. -/
theorem wh_dc1_of_dead (r : Rgn S Γ (M ++ L)) (W : Blocks S Γ L M)
    (U : Blocks S Γ (M ++ L) N) :
    Eqv (wh (N ++ M) ((r.lren (Ren.appR N)).lren (Ren.assocInv N))
        (catBlocks (fun _ x => (W x).lren (Ren.appR N)) U))
      (wh M r W) := by
  let V := catBlocks (fun _ x => (W x).lren (Ren.appR N)) U
  have weak : ∀ {Γ' : Ctx S} (q : Rgn S Γ' (M ++ L)),
      LEqv ((q.lren (Ren.appR N)).lren (Ren.assocInv N)).tr
        ((q.tr.ssubst (rstr (Ren.appR N) .stoup)).ssubst (rstr (Ren.assocInv N) .stoup)) :=
    fun q => (tr_lren _ _).trans ((tr_lren q _).ssubst_left _)
  obtain ⟨d, hd⟩ := LEqv.Proofs.whFix_split_dead (fun _ x => (W x).tr) (fun _ z => (V z).tr)
    (fun _ x => by simpa only [V, catBlocks, Var.appCases_appR] using weak (W x))
  refine (tr_wh _ _ V).trans (((weak r).ssubst_left _).trans (LEqv.trans ?_ (tr_wh M r W).symm))
  simp only [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
  apply LEqv.ssubst_right
  exact (LEqv.rstr_congr _ ((LEqv.rstr_congr _ (LEqv.cat_congr _ (.refl _) hd)).trans
    (LEqv.rstr_assocInv_cat _ _ N d))).trans (LEqv.rstr_appR_cat _ d)

end SSA.Rgn.Proofs
