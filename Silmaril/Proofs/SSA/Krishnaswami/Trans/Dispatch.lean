module

public import Silmaril.SSA.Krishnaswami.Trans.Dispatch.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Dispatch.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {K K₀ : S.LTy}

theorem proof_dispatch_ren : {Γ Δ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (t : Lbl S Γ K L) → (ρ : Ren Γ Δ) →
    (dispatch L v t).ren ρ = dispatch L (v.ren ρ) (t.ren ρ)
  | _, _, .arr _, _, _, _ => rfl
  | _, _, .prod L M, v, t, ρ => by
      simp only [dispatch, LTm.ren, proof_dispatch_ren L, proof_dispatch_ren M, wk_ren_lift, Tm.ren, Ren.lift]
  | _, _, .top, _, _, _ => rfl

theorem proof_dispatch_subst : {Γ Δ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (t : Lbl S Γ K L) → (σ : Subst Γ Δ) →
    (dispatch L v t).subst σ = dispatch L (v.subst σ) (t.subst σ)
  | _, _, .arr _, _, _, _ => rfl
  | _, _, .prod L M, v, t, σ => by
      simp only [dispatch, LTm.subst, proof_dispatch_subst L, proof_dispatch_subst M, wk_subst_lift, Tm.subst,
        Subst.lift, Tm.up]
  | _, _, .top, _, _, _ => rfl

theorem proof_dispatch_ssubst : {Γ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (t : Lbl S Γ K L) → (θ : Lbl S Γ K₀ K) →
    (dispatch L v t).ssubst θ = dispatch L v (t.ssubst θ)
  | _, .arr _, _, _, _ => rfl
  | _, .prod L M, v, t, θ => by
      simp only [dispatch, LTm.ssubst, proof_dispatch_ssubst L, proof_dispatch_ssubst M, wk_ssubst]
  | _, .top, _, _, _ => rfl

theorem proof_tab_subst : {Γ Δ : Ctx S} → (L : S.LTy) → (ρ : Reg S (L.erase :: Γ) K) →
    (σ : Subst Γ Δ) → (tab L ρ).subst σ = tab L (ρ.subst σ.lift)
  | _, _, .arr _, _, _ => rfl
  | _, _, .prod L M, ρ, σ => by
      simp only [tab, LTm.subst, proof_tab_subst L, proof_tab_subst M, subst_substTop, Tm.subst, Subst.lift,
        Tm.up]
  | _, _, .top, _, _ => rfl

theorem proof_tab_ren : {Γ Δ : Ctx S} → (L : S.LTy) → (ρ : Reg S (L.erase :: Γ) K) →
    (r : Ren Γ Δ) → (tab L ρ).ren r = tab L (ρ.ren r.lift)
  | _, _, .arr _, _, _ => rfl
  | _, _, .prod L M, ρ, r => by
      simp only [tab, LTm.ren, proof_tab_ren L, proof_tab_ren M, ren_substTop, Tm.ren, Ren.lift]
  | _, _, .top, _, _ => rfl

theorem proof_tab_wk (L : S.LTy) (ρ : Reg S (L.erase :: Γ) K) {B : S.Ty} :
    (tab L ρ).wk (B := B) = tab L ρ.wk₁ :=
  proof_tab_ren L ρ Ren.wk

theorem proof_tab_ssubst : {Γ : Ctx S} → (L : S.LTy) → (ρ : Reg S (L.erase :: Γ) K) →
    (θ : Lbl S Γ K₀ K) → (tab L ρ).ssubst θ = tab L (ρ.ssubst θ.wk)
  | _, .arr _, _, _ => rfl
  | _, .prod L M, ρ, θ => by
      simp only [tab, LTm.ssubst, proof_tab_ssubst L, proof_tab_ssubst M, ssubst_wk_substTop]
  | _, .top, _, _ => rfl

theorem Pure.proof_dispatch : {Γ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    {t : Lbl S Γ K L} → t.Pure → (dispatch L v t).Pure
  | _, .arr _, v, _, h => .app v h
  | _, .prod L M, v, _, h =>
      .case v (Pure.proof_dispatch L _ (.fst (h.ren _))) (Pure.proof_dispatch M _ (.snd (h.ren _)))
  | _, .top, v, _, _ => .abort v

end LTm

namespace LEqv

open LTm

variable {Γ : Ctx S} {K : S.LTy}

theorem proof_dispatch : {Γ : Ctx S} → (L : S.LTy) → {v v' : Tm S .pure Γ L.erase} →
    {t t' : Lbl S Γ K L} → VEqv v v' → LEqv t t' → LEqv (dispatch L v t) (dispatch L v' t')
  | _, .arr _, _, _, _, _, hv, ht => .app_congr ht hv
  | _, .prod L M, _, _, _, _, hv, ht =>
      .case_congr hv (LEqv.proof_dispatch L (.refl _) (.fst_congr ht.wk))
        (LEqv.proof_dispatch M (.refl _) (.snd_congr ht.wk))
  | _, .top, _, _, _, _, hv, _ => .abort_congr hv

theorem proof_dispatch_congr (L : S.LTy) (v : Tm S .pure Γ L.erase) {t t' : Lbl S Γ K L}
    (h : LEqv t t') : LEqv (LTm.dispatch L v t) (LTm.dispatch L v t') :=
  LEqv.proof_dispatch L (.refl v) h

theorem proof_tab_congr : {Γ : Ctx S} → (L : S.LTy) → {ρ ρ' : Reg S (L.erase :: Γ) K} →
    LEqv ρ ρ' → LEqv (tab L ρ) (tab L ρ')
  | _, .arr _, _, _, h => .lam_congr h
  | _, .prod L M, _, _, h => .pair_congr (proof_tab_congr L (h.subst _)) (proof_tab_congr M (h.subst _))
  | _, .top, _, _, _ => .refl _

theorem proof_dispatch_tab : {Γ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (ρ : Reg S (L.erase :: Γ) K) → LEqv (LTm.dispatch L v (tab L ρ)) (ρ.subst₁ v)
  | _, .arr _, v, ρ => .arr_beta ρ v
  | _, .prod L M, v, ρ => by
      have h₁ : LEqv (LTm.dispatch L (.var .z) (.fst (tab (.prod L M) ρ).wk))
          (ρ.substTop (.inl (.var .z))) := by
        refine (proof_dispatch_congr L _ (LEqv.fst_pair _ _)).trans ?_
        rw [proof_tab_ren]
        refine (proof_dispatch_tab L _ _).trans (.of_eq ?_)
        exact wk₁_subst₁_var _
      have h₂ : LEqv (LTm.dispatch M (.var .z) (.snd (tab (.prod L M) ρ).wk))
          (ρ.substTop (.inr (.var .z))) := by
        refine (proof_dispatch_congr M _ (LEqv.snd_pair _ _)).trans ?_
        rw [proof_tab_ren]
        refine (proof_dispatch_tab M _ _).trans (.of_eq ?_)
        exact wk₁_subst₁_var _
      exact (LEqv.case_congr (.refl v) h₁ h₂).trans (.case_eta v ρ)
  | _, .top, v, ρ => .zero_eta v ρ

theorem proof_tab_case (L M : S.LTy) (ρ₁ : Reg S (L.erase :: Γ) K) (ρ₂ : Reg S (M.erase :: Γ) K) :
    LEqv (tab (.prod L M) (.case (.var .z) ρ₁.wk₁ ρ₂.wk₁)) (.pair (tab L ρ₁) (tab M ρ₂)) := by
  refine .pair_congr (proof_tab_congr L ?_) (proof_tab_congr M ?_)
  · simp only [LTm.substTop, LTm.subst, Tm.subst, Subst.cons, Tm.up]
    refine (LEqv.case_beta_l _ _ _).trans (.of_eq ?_)
    rw [wk₁_subst_lift_cons, subst_wk_lift, wk₁_subst₁_var]
  · simp only [LTm.substTop, LTm.subst, Tm.subst, Subst.cons, Tm.up]
    refine (LEqv.case_beta_r _ _ _).trans (.of_eq ?_)
    rw [wk₁_subst_lift_cons, subst_wk_lift, wk₁_subst₁_var]

theorem proof_tab_dispatch : {Γ : Ctx S} → (L : S.LTy) → (t : Lbl S Γ K L) →
    LEqv (tab L (LTm.dispatch L (.var .z) t.wk)) t
  | _, .arr _, t => .arr_eta t
  | _, .prod L M, t => by
      have e : LTm.dispatch (.prod L M) (.var .z) t.wk
          = .case (.var .z) (LTm.dispatch L (.var .z) (LTm.fst t).wk).wk₁
              (LTm.dispatch M (.var .z) (LTm.snd t).wk).wk₁ := by
        simp only [LTm.dispatch, LTm.wk₁, proof_dispatch_ren, LTm.ren, wk_ren_lift, Tm.ren, Ren.lift]
      rw [e]
      exact (proof_tab_case L M _ _).trans
        ((LEqv.pair_congr (proof_tab_dispatch L (.fst t)) (proof_tab_dispatch M (.snd t))).trans
          (.pair_eta t))
  | _, .top, t => (LEqv.top_eta t).symm

theorem proof_tab_dispatch_arr (L M : S.LTy) (t : Lbl S Γ K (.prod (.arr L.erase) (.arr M.erase))) :
    LEqv (tab (.prod L M) (LTm.dispatch (.prod (.arr L.erase) (.arr M.erase)) (.var .z) t.wk))
      (.pair (unpack L (.fst t)) (unpack M (.snd t))) := by
  have e : LTm.dispatch (.prod (.arr L.erase) (.arr M.erase)) (.var .z) t.wk
      = .case (.var .z) (LTm.app (LTm.fst t).wk (.var .z)).wk₁
          (LTm.app (LTm.snd t).wk (.var .z)).wk₁ := by
    simp only [LTm.dispatch, LTm.wk₁, LTm.ren, wk_ren_lift, Tm.ren, Ren.lift]
  rw [e]
  exact proof_tab_case L M _ _

theorem proof_pack_unpack (L : S.LTy) (t' : Lbl S Γ K (.arr L.erase)) :
    LEqv (pack L (unpack L t')) t' := by
  refine (LEqv.lam_congr ?_).trans (.arr_eta t')
  rw [unpack, proof_tab_wk]
  refine (proof_dispatch_tab L _ _).trans (.of_eq ?_)
  exact wk₁_subst₁_var _

end LEqv

end SSA
