module

public import Silmaril.SSA.Krishnaswami.Lex.Bekic.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.Bekic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Bekic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm

namespace LEqv

variable {Γ : Ctx S} {K N N₁ N₂ : Ctx S} {Q L₀ : S.LTy}

/-- Re-bracketing a record: `(s ⋆ (t₁ ⋆ t₂))` restricted along `assocInv` is
`(s ⋆ t₁) ⋆ t₂`. -/
theorem rstr_assocInv_cat (s : Lbl S Γ L₀ (lty K)) (t₁ : Lbl S Γ L₀ (lty N₁)) :
    (N₂ : Ctx S) → (t₂ : Lbl S Γ L₀ (lty N₂)) →
    LEqv (rstr (Ren.assocInv N₂) (cat (N₂ ++ N₁) s (cat N₂ t₁ t₂)))
      (cat N₂ (cat N₁ s t₁) t₂) :=
  proof_rstr_assocInv_cat s t₁

/-- (BW), ssa.md §2.6, as a statement about the record of blocks:
`F_{(W₁, W₂)} = F_{W₁'} ⋆ F_{W₂}[k ⋆ F_{W₁'} / k₁']`,
where `W₁'` has the blocks `tᵢ where W₂`. -/
theorem whFix_bekic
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
          (cat N₁ .stoup (whFix N₁ fun _ x => (w₁ x).ssubst (cat N₂ .stoup (whFix N₂ w₂)).wk)))) :=
  proof_whFix_bekic w₁ w₂ w hw₂ hw₁

end LEqv

end SSA
