module

public import Silmaril.SSA.Krishnaswami.Trans.Dispatch.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm

namespace Tm

theorem proof_Cren_ssubst : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → {L L₀ : S.LTy} →
    (a : Tm S ε Γ A) → (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) → (θ : Lbl S Δ L₀ L) →
    (a.Cren ρ r).ssubst θ = a.Cren ρ (r.ssubst θ.wk)
  | _, _, _, _, _, _, .var x, ρ, r, θ => by simp only [Tm.Cren, ssubst_wk_subst₁]
  | _, _, _, _, _, _, .pop p a, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, LTm.ssubst, ssubst_wk_wk₁]
  | _, _, _, _, _, _, .eop f a, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, LTm.ssubst, ssubst_wk_wk₁]
  | _, _, _, _, _, _, .let_ a b, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, proof_Cren_ssubst b, ssubst_wk_wk₁]
  | _, _, _, _, _, _, .unit, ρ, r, θ => by simp only [Tm.Cren, ssubst_wk_subst₁]
  | _, _, _, _, _, _, .pair a b, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, proof_Cren_ssubst b, LTm.ssubst, ssubst_wk_ren_lift, wk_wk]
  | _, _, _, _, _, _, .letpair a b, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, proof_Cren_ssubst b, LTm.ssubst, ssubst_wk_ren_lift, LTm.wk,
        LTm.ren_ren]
  | _, _, _, _, _, _, .inl a, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, LTm.ssubst, ssubst_wk_wk₁]
  | _, _, _, _, _, _, .inr a, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, LTm.ssubst, ssubst_wk_wk₁]
  | _, _, _, _, _, _, .case a b c, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, LTm.ssubst, ssubst_wk_wk₁]
  | _, _, _, _, _, _, .abort a, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, LTm.ssubst]
  | _, _, _, _, _, _, .iter a b, ρ, r, θ => by
      simp only [Tm.Cren, proof_Cren_ssubst a, LTm.ssubst, ssubst_wk_wk₁]

theorem proof_Cren_congr : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} →
    (a : Tm S ε Γ A) → (ρ : Ren Γ Δ) → {r r' : Reg S (A :: Δ) L} → LEqv r r' →
    LEqv (a.Cren ρ r) (a.Cren ρ r')
  | _, _, _, _, _, .var _, _, _, _, h => h.subst _
  | _, _, _, _, _, .pop p a, ρ, _, _, h => proof_Cren_congr a ρ (.let_congr (.refl _) h.wk₁)
  | _, _, _, _, _, .eop f a, ρ, _, _, h => proof_Cren_congr a ρ (.op_congr f (.refl _) h.wk₁)
  | _, _, _, _, _, .let_ a b, ρ, _, _, h => proof_Cren_congr a ρ (proof_Cren_congr b _ h.wk₁)
  | _, _, _, _, _, .unit, _, _, _, h => h.subst _
  | _, _, _, _, _, .pair a b, ρ, _, _, h =>
      proof_Cren_congr a ρ (proof_Cren_congr b _ (.let_congr (.refl _) (h.ren _)))
  | _, _, _, _, _, .letpair a b, ρ, _, _, h =>
      proof_Cren_congr a ρ (.letpair_congr (.refl _) (proof_Cren_congr b _ (h.ren _)))
  | _, _, _, _, _, .inl a, ρ, _, _, h => proof_Cren_congr a ρ (.let_congr (.refl _) h.wk₁)
  | _, _, _, _, _, .inr a, ρ, _, _, h => proof_Cren_congr a ρ (.let_congr (.refl _) h.wk₁)
  | _, _, _, _, _, .case a _ _, ρ, _, _, h =>
      proof_Cren_congr a ρ (.slet_congr (.lam_congr h.wk₁) (.refl _))
  | _, _, _, _, _, .abort _, _, _, _, _ => .refl _
  | _, _, _, _, _, .iter a _, ρ, _, _, h =>
      proof_Cren_congr a ρ (.app_congr (.fix_congr (.lam_congr h.wk₁) (.refl _)) (.refl _))

theorem proof_Cren_case {ε : Eff} {Γ Δ : Ctx S} {A B C : S.Ty} {L : S.LTy} (a : Tm S ε Γ (.sum A B))
    (b : Tm S ε (A :: Γ) C) (c : Tm S ε (B :: Γ) C) (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.case a b c).Cren ρ r)
      (a.Cren ρ (.case (.var .z) (b.Cren (ρ.comp Ren.wk).lift r.wk₁.wk₁)
        (c.Cren (ρ.comp Ren.wk).lift r.wk₁.wk₁))) := by
  have key : ∀ {X : S.Ty} (d : Tm S ε (X :: Γ) C),
      LEqv ((d.Cren (ρ.comp (Ren.wk (A := .sum A B))).lift (.app .stoup (.var .z))).ssubst
        (LTm.lam r.wk₁).wk) (d.Cren (ρ.comp Ren.wk).lift r.wk₁.wk₁) := by
    intro X d
    rw [proof_Cren_ssubst]
    refine proof_Cren_congr d _ ?_
    simp only [LTm.ssubst, LTm.ren]
    refine (LEqv.arr_beta _ _).trans (LEqv.of_eq ?_)
    exact LTm.wk₁_subst₁_var _
  simp only [Tm.Cren]
  refine proof_Cren_congr a ρ ?_
  refine (LEqv.slet_beta _ _).trans ?_
  simp only [LTm.ssubst]
  exact .case_congr (.refl _) (key b) (key c)

end Tm

end SSA
