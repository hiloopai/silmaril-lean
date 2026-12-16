module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Groups

/-! Collecting adjacent where groups preserves the scheduled transfers. -/

public section

namespace SSA.Closure.Paths.Proofs

open Process SSA.Ord

variable {M : Schema} {I : Runtime M} {Z X : Type} {Γ Δ L N K : Ctx M.sig}

private theorem cat_assoc (f : Target I N → X) (g : Target I K → X) (h : Target I L → X) :
    cat (cat f g) h ∘ Target.map (Ren.assocInv N) = cat f (cat g h) := by
  apply funext
  apply target_cases
  · intro A i v; simp only [Function.comp_apply, Target.map, Ren.assocInv_appL, cat_l]
  · intro A i v
    cases i using Var.appCases K <;>
      simp only [Function.comp_apply, Target.map, Ren.assocInv_appR_appL, Ren.assocInv_appR_appR, cat_l, cat_r]

variable (I) (s : Bool) (W : Blocks M.sig Γ L N) (γ : I.ctx Γ) (k : Target I L → Process I Z)

theorem group_ren (ρ : Ren Γ Δ) (δ : I.ctx Δ) :
    group I s (fun _ x => (W x).ren ρ.lift) δ k = group I s W (I.model.ren ρ δ) k := by
  simp only [group, region_ren, I.model.ren_lift]
  rfl

private theorem group_cat (U : Blocks M.sig Γ (N ++ L) K) :
    group I s (Rgn.catBlocks (fun _ i => (W i).lren (Ren.appR K)) U) γ k =
      cat (group I s U γ (cat (group I s W γ k) k)) (group I s W γ k) := by
  symm
  apply group_unique
  intro A i v
  cases i using Var.appCases K
  · rw [cat_l, Rgn.catBlocks_appL, region_lren, cat_assoc, group_eq]
  · rw [cat_r, Rgn.catBlocks_appR, region_lren, cat_assoc, region_lren, cat_right, group_eq]

theorem collect {J : Ctx M.sig} (β : SRgn M.sig Γ J) (e : J = N ++ L)
    (U : ∀ ⦃A⦄, Var N A → SRgn M.sig (A :: Γ) (N ++ L)) :
    region I false (SRgn.whS N (e ▸ β) U).rgn γ k =
      region I false (e ▸ β : SRgn M.sig Γ (N ++ L)).rgn γ (cat (group I false (fun _ x => (U x).rgn) γ k) k) := by
  induction β generalizing N L with
  | tmr K t V =>
    cases e
    simp only [SRgn.whS, SRgn.rgn, SRgn.rgn_catBlocks, SRgn.rgn_lren, Tmr.rgn_ren,
      Rgn.ren_id, region_wh, region_lren, group_cat, cat_assoc]
  | let_ _ _ ih | pop _ _ _ ih | eop _ _ _ ih | letpair _ _ ih =>
    cases e
    simp only [SRgn.whS, SRgn.rgn, region, ih _ _ rfl, SRgn.rgn_ren, group_ren,
      I.model.ren_wk, I.model.ren_wk_wk]
    rfl

end SSA.Closure.Paths.Proofs
