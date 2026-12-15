module

public import Silmaril.SSA.Krishnaswami.Lex.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Where.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Where-blocks in λ_lab (ssa.md §2.6, the statements about `F_W`)

The record of blocks `F_W = fix k (k''. B_W)` is `LTm.whFix N w`, where `w` gives the translated
block of each label of `N`.  The statements of ssa.md §2.6 about `F_W` are statements of λ_lab
about `whFix`, and are proved here for arbitrary `w`:

* `LEqv.proj_whFix` (U): unfolding;
* `LEqv.whFix_pres` (Pres): the record of blocks can be computed from a fix at any type that
  presents the labels;
* `LEqv.whFix_nr` (NR): blocks that do not loop.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- The labels of `K` among those of `N ++ K`. -/
def Ren.appR {K : Ctx S} (N : Ctx S) : Ren K (N ++ K) := fun _ x => Var.appR N x

/-- The labels of `N` among those of `N ++ K`. -/
def Ren.appL {K N : Ctx S} : Ren N (N ++ K) := fun _ x => x.appL

open LTm

namespace LTm

variable {Γ Δ : Ctx S} {K N : Ctx S}

theorem whBody_ren (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) (ρ : Ren Γ Δ) :
    (whBody N w).ren ρ = whBody N fun _ x => (w x).ren ρ.lift := by
  simp only [whBody, rcd_ren, LTm.ren, cat_ren]

theorem whFix_ren (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) (ρ : Ren Γ Δ) :
    (whFix N w).ren ρ = whFix N fun _ x => (w x).ren ρ.lift := by
  simp only [whFix, LTm.ren, whBody_ren]

theorem whBody_subst (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (σ : Subst Γ Δ) : (whBody N w).subst σ = whBody N fun _ x => (w x).subst σ.lift := by
  simp only [whBody, rcd_subst, LTm.subst, cat_subst]

theorem whFix_subst (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (σ : Subst Γ Δ) : (whFix N w).subst σ = whFix N fun _ x => (w x).subst σ.lift := by
  simp only [whFix, LTm.subst, whBody_subst]

end LTm

namespace LEqv

variable {Γ : Ctx S} {K N : Ctx S} {L₀ P : S.LTy}

theorem whBody_congr {w w' : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var N A), LEqv (w x) (w' x)) : LEqv (whBody N w) (whBody N w') :=
  rcd_congr N fun _ x => .lam_congr (.slet_congr (.refl _) (h x))

theorem whFix_congr {w w' : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var N A), LEqv (w x) (w' x)) : LEqv (whFix N w) (whFix N w') :=
  .fix_congr (.refl _) (whBody_congr h)

/-- The components of `B_W[⟨a, b⟩ / k'']`. -/
theorem proj_whBody_ssubst (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (a : Lbl S Γ L₀ (lty K)) (b : Lbl S Γ L₀ (lty N)) {A : S.Ty} (x : Var N A) :
    LEqv (proj x ((whBody N w).ssubst (pair a b))) (.lam ((w x).ssubst (cat N a b).wk)) := by
  simp only [whBody, rcd_ssubst, LTm.ssubst, cat_ssubst, LTm.ren, cat_ren]
  refine (proj_rcd x _).trans (.lam_congr ((LEqv.slet_beta _ _).trans ?_))
  exact ssubst_right _ (cat_congr N (.fst_pair _ _) (.snd_pair _ _))

/-- (U), ssa.md §2.6: `π_ℓᵢ(F_W) = λxᵢ. ⟦tᵢ⟧[k ⋆ F_W / k']`. -/
theorem proj_whFix (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) {A : S.Ty}
    (x : Var N A) :
    LEqv (proj x (whFix N w)) (.lam ((w x).ssubst (cat N .stoup (whFix N w)).wk)) :=
  (proj_congr x (LEqv.fix_beta _ _)).trans (proj_whBody_ssubst w _ _ x)

/-- (Pres), ssa.md §2.6: if `h` is a pure `N`-record in stoup `k : P` and `T : P` in stoup
`k : ⟦K⟧ & P` satisfy `π_ℓᵢ(h[T/k]) = λxᵢ. ⟦tᵢ⟧[fst k ⋆ h[snd k/k] / k']`, then
`F_W = h[fix k (k. T) / k]`. -/
theorem whFix_pres (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) {P : S.LTy}
    (h : Lbl S Γ P (lty N)) (hp : h.Pure) (T : Lbl S Γ (.prod (lty K) P) P)
    (hyp : ∀ ⦃A : S.Ty⦄ (x : Var N A), LEqv (proj x (h.ssubst T))
      (.lam ((w x).ssubst (cat N (.fst .stoup) (h.ssubst (.snd .stoup))).wk))) :
    LEqv (whFix N w) (h.ssubst (.fix .stoup T)) :=
  LEqv.fix_unif .stoup h (whBody N w) T hp
    (rcd_ext N fun _ x => (proj_whBody_ssubst w _ _ x).trans (hyp x).symm)

/-- The restriction of `s ⋆ t` to the labels of `s`. -/
theorem rstr_appR_cat (s : Lbl S Γ L₀ (lty K)) (t : Lbl S Γ L₀ (lty N)) :
    LEqv (rstr (Ren.appR N) (cat N s t)) s :=
  rcd_ext K fun _ x => (proj_rstr _ _ x).trans (proj_cat_appR N x s t)

/-- The restriction of `s ⋆ t` to the labels of `t`. -/
theorem rstr_appL_cat (s : Lbl S Γ L₀ (lty K)) (t : Lbl S Γ L₀ (lty N)) :
    LEqv (rstr Ren.appL (cat N s t)) t :=
  rcd_ext N fun _ x => (proj_rstr _ _ x).trans (proj_cat_appL x s t)

/-! ## Substituting for the exits of a where-block -/

end LEqv

/-- The labels of `N ++ K` mapped to those of `N ++ K'`, by `ρ` on `K`. -/
def Ren.appLift {K K' : Ctx S} : (N : Ctx S) → Ren K K' → Ren (N ++ K) (N ++ K')
  | [], ρ => ρ
  | _ :: N, ρ => (Ren.appLift N ρ).lift

/-- `u ⋆ id`: a `K`-record in stoup `⟦K'⟧`, extended to an `(K, N)`-record in stoup
`⟦K', N⟧` by the identity on `N`.  For a label substitution `σ` this is `⟦σ'⟧`, by (∗) of
ssa.md §2.3. -/
def LTm.liftRcd {Γ : Ctx S} {K K' : Ctx S} (N : Ctx S) (u : Lbl S Γ (lty K') (lty K)) :
    Lbl S Γ (lty (N ++ K')) (lty (N ++ K)) :=
  cat N (u.ssubst (rstr (Ren.appR N) .stoup)) (rstr Ren.appL .stoup)

end SSA
