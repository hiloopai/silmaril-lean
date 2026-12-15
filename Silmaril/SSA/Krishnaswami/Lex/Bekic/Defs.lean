module

public import Silmaril.SSA.Krishnaswami.Lex.Where.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Bekic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Bekić for where-blocks, in λ_lab (ssa.md §2.6, (BW))

`LEqv.whFix_bekic`: the record of blocks of a where-block `(W₁, W₂)` is computed by solving for
`W₂` with the labels of `W₁` as exits, and then for `W₁`.

The where-block `(W₁, W₂)` declares the labels `N₂ ++ N₁` in label context `K`, and its blocks
are typed in `(N₂ ++ N₁) ++ K`.  The nested form has them in `N₂ ++ (N₁ ++ K)`.  The two label
contexts are related by the renaming `Ren.assocInv`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm

/-- Re-bracketing of label contexts: `N₂ ++ (N₁ ++ K)` to `(N₂ ++ N₁) ++ K`. -/
def Ren.assocInv {K N₁ : Ctx S} : (N₂ : Ctx S) → Ren (N₂ ++ (N₁ ++ K)) ((N₂ ++ N₁) ++ K)
  | [] => Ren.id _
  | _ :: N₂ => (Ren.assocInv N₂).lift

namespace LTm

variable {Γ : Ctx S} {N : Ctx S} {Q L₀ L₁ : S.LTy}

/-- The record of the blocks `w`, with the record `θ` for their stoup:
`⟨λxᵢ. wᵢ[θ/k']⟩ᵢ`. -/
def lamRcd (N : Ctx S) (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) Q) (θ : Lbl S Γ L₀ Q) :
    Lbl S Γ L₀ (lty N) :=
  rcd N fun _ x => .lam ((w x).ssubst θ.wk)

theorem lamRcd_ssubst (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) Q) (θ : Lbl S Γ L₁ Q)
    (φ : Lbl S Γ L₀ L₁) : (lamRcd N w θ).ssubst φ = lamRcd N w (θ.ssubst φ) := by
  simp only [lamRcd, rcd_ssubst, LTm.ssubst, ssubst_ssubst, wk_ssubst]

theorem rstr_lift {K K' : Ctx S} {A : S.Ty} (ρ : Ren K K')
    (t : Lbl S Γ L₀ (lty (A :: K'))) :
    rstr (ρ.lift (A := A)) t = pair (rstr ρ (fst t)) (snd t) := rfl

end LTm

namespace LEqv

variable {Γ : Ctx S} {K N N₁ N₂ : Ctx S} {Q L₀ : S.LTy}

theorem lamRcd_congr (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) Q) {θ θ' : Lbl S Γ L₀ Q}
    (h : LEqv θ θ') : LEqv (lamRcd N w θ) (lamRcd N w θ') :=
  rcd_congr N fun _ x => .lam_congr (ssubst_right (w x) h.wk)

theorem proj_lamRcd (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) Q) (θ : Lbl S Γ L₀ Q)
    {A : S.Ty} (x : Var N A) : LEqv (proj x (lamRcd N w θ)) (.lam ((w x).ssubst θ.wk)) :=
  proj_rcd x _

theorem whBody_ssubst_pair (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (a : Lbl S Γ L₀ (lty K)) (b : Lbl S Γ L₀ (lty N)) :
    LEqv ((whBody N w).ssubst (pair a b)) (lamRcd N w (cat N a b)) :=
  eq_rcd N fun _ x => proj_whBody_ssubst w a b x

theorem whBody_eq (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) :
    LEqv (whBody N w) (lamRcd N w (cat N (.fst .stoup) (.snd .stoup))) :=
  eq_rcd N fun _ x => by
    simpa only [LTm.wk, cat_ren, LTm.ren] using proj_whBody w x

/-- The body of a where-block whose blocks are `w` with `θ` for their stoup. -/
theorem whBody_comp (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) Q)
    (θ : Lbl S Γ (lty (N ++ K)) Q) :
    LEqv (whBody N fun _ x => (w x).ssubst θ.wk)
      (lamRcd N w (θ.ssubst (cat N (.fst .stoup) (.snd .stoup)))) :=
  (whBody_eq _).trans (.of_eq (by simp only [lamRcd, LTm.ssubst_ssubst, wk_ssubst]))

end LEqv

end SSA
