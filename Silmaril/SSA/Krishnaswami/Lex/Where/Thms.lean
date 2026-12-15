module

public import Silmaril.SSA.Krishnaswami.Lex.Where.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.Where

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Where.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm

namespace LEqv

variable {Γ : Ctx S} {K N : Ctx S} {L₀ P : S.LTy}

/-- (NR), ssa.md §2.6: if no block jumps to `N`, then `F_W = ⟨λxᵢ. ⟦tᵢ⟧_K⟩ᵢ`.  The hypothesis
is stated as in (E2)(c): each translated block is a region in label context `K`, restricted. -/
theorem whFix_nr (w₀ : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty K)) :
    LEqv (whFix N fun _ x => (w₀ x).ssubst (rstr (Ren.appR N) .stoup))
      (rcd N fun _ x => .lam (w₀ x)) :=
  proof_whFix_nr w₀

end LEqv

theorem Ren.appLift_appL {K K' : Ctx S} (ρ : Ren K K') : {N : Ctx S} → {A : S.Ty} →
    (x : Var N A) → Ren.appLift N ρ x.appL = x.appL :=
  @Ren.proof_appLift_appL S K K' ρ

theorem Ren.appLift_appR {K K' : Ctx S} (ρ : Ren K K') {A : S.Ty} : (N : Ctx S) →
    (x : Var K A) → Ren.appLift N ρ (Var.appR N x) = Var.appR N (ρ x) :=
  Ren.proof_appLift_appR ρ

theorem LTm.liftRcd_ren {Γ Δ : Ctx S} {K K' : Ctx S} (N : Ctx S)
    (u : Lbl S Γ (lty K') (lty K)) (ρ : Ren Γ Δ) :
    (liftRcd N u).ren ρ = liftRcd N (u.ren ρ) :=
  LTm.proof_liftRcd_ren N u ρ

namespace LEqv

variable {Γ : Ctx S} {K K' N : Ctx S} {L₀ P : S.LTy}

theorem liftRcd_congr {u u' : Lbl S Γ (lty K') (lty K)} (h : LEqv u u') :
    LEqv (liftRcd N u) (liftRcd N u') :=
  cat_congr N (h.ssubst_left _) (.refl _)

/-- (∗) of ssa.md §2.3: `(u ⋆ id)[a ⋆ b / k'] = u[a/k] ⋆ b`. -/
theorem liftRcd_ssubst_cat (u : Lbl S Γ (lty K') (lty K)) (a : Lbl S Γ L₀ (lty K'))
    (b : Lbl S Γ L₀ (lty N)) :
    LEqv ((liftRcd N u).ssubst (cat N a b)) (cat N (u.ssubst a) b) :=
  proof_liftRcd_ssubst_cat u a b

/-- The restriction along a lifted map of labels is the lifted restriction. -/
theorem rstr_appLift (ρ : Ren K K') :
    LEqv (rstr (Ren.appLift N ρ) (.stoup : Lbl S Γ (lty (N ++ K')) _))
      (liftRcd N (rstr ρ .stoup)) :=
  proof_rstr_appLift ρ

/-- `π_ℓᵢ(B_W) = λxᵢ. ⟦tᵢ⟧[fst k'' ⋆ snd k'' / k']`. -/
theorem proj_whBody (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K))) {A : S.Ty}
    (x : Var N A) :
    LEqv (proj x (whBody N w)) (.lam ((w x).ssubst (cat N (.fst .stoup) (.snd .stoup)))) :=
  proof_proj_whBody w x

/-- Step 2 of (E2)(b), ssa.md §2.3: `F_{[σ']W} = F_W[⟦σ⟧/k]`, for any record `u` in place of
`⟦σ⟧`.  This is fix-nat. -/
theorem whFix_liftRcd (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (u : Lbl S Γ (lty K') (lty K)) :
    LEqv (whFix N fun _ x => (w x).ssubst (liftRcd N u).wk) ((whFix N w).ssubst u) :=
  proof_whFix_liftRcd w u

/-- Step 3 of (E2)(b), ssa.md §2.3: substituting a record for the exits of a where-block. -/
theorem wh_ssubst (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (r : Reg S Γ (lty (N ++ K))) (u : Lbl S Γ (lty K') (lty K)) :
    LEqv (.slet (cat N .stoup (whFix N fun _ x => (w x).ssubst (liftRcd N u).wk))
        (r.ssubst (liftRcd N u)))
      ((LTm.slet (cat N .stoup (whFix N w)) r).ssubst u) :=
  proof_wh_ssubst w r u

end LEqv

end SSA
