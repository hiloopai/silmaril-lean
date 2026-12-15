module

public import Silmaril.SSA.Krishnaswami.EEC.Derived.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section


namespace SSA

namespace EEC

variable {S : Sig}

mutual
theorem Val.proof_isPure_ren : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') (v : Val S Γ A),
    (v.ren ρ).isPure = v.isPure
  | _, _, _, ρ, .var x => rfl
  | _, _, _, ρ, .unit => by
    simp only [Val.ren, Val.isPure]
  | _, _, _, ρ, .pair v w => by
    simp only [Val.ren, Val.isPure, Val.proof_isPure_ren ρ v, Val.proof_isPure_ren ρ w]
  | _, _, _, ρ, .pop p v => by
    simp only [Val.ren, Val.isPure, Val.proof_isPure_ren ρ v]
  | _, _, _, ρ, .inl v => by
    simp only [Val.ren, Val.isPure, Val.proof_isPure_ren ρ v]
  | _, _, _, ρ, .inr v => by
    simp only [Val.ren, Val.isPure, Val.proof_isPure_ren ρ v]
  | _, _, _, ρ, .llam t => by
    simp only [Val.ren, Val.isPure, Cmp.proof_isPure_ren ρ t]
  | _, _, _, ρ, .let_ v w => by
    simp only [Val.ren, Val.isPure, Val.proof_isPure_ren ρ v, Val.proof_isPure_ren ρ.lift w]
  | _, _, _, ρ, .letpair v w => by
    simp only [Val.ren, Val.isPure, Val.proof_isPure_ren ρ v, Val.proof_isPure_ren ρ.lift.lift w]
  | _, _, _, ρ, .case v w₁ w₂ => by
    simp only [Val.ren, Val.isPure, Val.proof_isPure_ren ρ v, Val.proof_isPure_ren ρ.lift w₁, Val.proof_isPure_ren ρ.lift w₂]
  | _, _, _, ρ, .abort v => by
    simp only [Val.ren, Val.isPure, Val.proof_isPure_ren ρ v]
theorem Cmp.proof_isPure_ren : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (ρ : Ren Γ Γ')
    (t : Cmp S Γ Δ P), (t.ren ρ).isPure = t.isPure
  | _, _, _, _, ρ, .let_ v t => by
    simp only [Cmp.ren, Cmp.isPure, Val.proof_isPure_ren ρ v, Cmp.proof_isPure_ren ρ.lift t]
  | _, _, _, _, ρ, .letpair v t => by
    simp only [Cmp.ren, Cmp.isPure, Val.proof_isPure_ren ρ v, Cmp.proof_isPure_ren ρ.lift.lift t]
  | _, _, _, _, ρ, .case v t₁ t₂ => by
    simp only [Cmp.ren, Cmp.isPure, Val.proof_isPure_ren ρ v, Cmp.proof_isPure_ren ρ.lift t₁, Cmp.proof_isPure_ren ρ.lift t₂]
  | _, _, _, _, ρ, .abort v => by
    simp only [Cmp.ren, Cmp.isPure, Val.proof_isPure_ren ρ v]
  | _, _, _, _, ρ, .stoup => by
    simp only [Cmp.ren, Cmp.isPure]
  | _, _, _, _, ρ, .lapp v t => by
    simp only [Cmp.ren, Cmp.isPure]
  | _, _, _, _, ρ, .slet t u => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t, Cmp.proof_isPure_ren ρ u]
  | _, _, _, _, ρ, .star => by
    simp only [Cmp.ren, Cmp.isPure]
  | _, _, _, _, ρ, .letstar t u => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t, Cmp.proof_isPure_ren ρ u]
  | _, _, _, _, ρ, .tens v t => by
    simp only [Cmp.ren, Cmp.isPure, Val.proof_isPure_ren ρ v, Cmp.proof_isPure_ren ρ t]
  | _, _, _, _, ρ, .lettens t u => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t, Cmp.proof_isPure_ren ρ.lift u]
  | _, _, _, _, ρ, .lam t => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ.lift t]
  | _, _, _, _, ρ, .app t v => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t, Val.proof_isPure_ren ρ v]
  | _, _, _, _, ρ, .pair t u => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t, Cmp.proof_isPure_ren ρ u]
  | _, _, _, _, ρ, .fst t => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t]
  | _, _, _, _, ρ, .snd t => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t]
  | _, _, _, _, ρ, .top => by
    simp only [Cmp.ren, Cmp.isPure]
  | _, _, _, _, ρ, .inl t => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t]
  | _, _, _, _, ρ, .inr t => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t]
  | _, _, _, _, ρ, .match_ t u₁ u₂ => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t, Cmp.proof_isPure_ren ρ u₁, Cmp.proof_isPure_ren ρ u₂]
  | _, _, _, _, ρ, .absurd t => by
    simp only [Cmp.ren, Cmp.isPure, Cmp.proof_isPure_ren ρ t]
  | _, _, _, _, ρ, .opd f v => by
    simp only [Cmp.ren, Cmp.isPure]
  | _, _, _, _, ρ, .opl f v t => by
    simp only [Cmp.ren, Cmp.isPure]
  | _, _, _, _, ρ, .iter s t => by
    simp only [Cmp.ren, Cmp.isPure]
  | _, _, _, _, ρ, .fix s t => by
    simp only [Cmp.ren, Cmp.isPure]
end

theorem Subst.proof_isPure_lift {Γ Γ' : Ctx S} {A : VTy S.Base} {σ : Subst Γ Γ'}
    (h : ∀ (B : VTy S.Base) (x : Var Γ B), (σ x).isPure = true) :
    ∀ (B : VTy S.Base) (x : Var (A :: Γ) B), (σ.lift x).isPure = true
  | _, .z => rfl
  | _, .s x => (Val.proof_isPure_ren Ren.wk (σ x)).trans (h _ x)

mutual
theorem Val.proof_isPure_subst : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} {σ : Subst Γ Γ'}
    (_ : ∀ (B : VTy S.Base) (x : Var Γ B), (σ x).isPure = true) (v : Val S Γ A),
    (v.subst σ).isPure = v.isPure
  | _, _, _, _, h, .var x => h _ x
  | _, _, _, _, h, .unit => by
    simp only [Val.subst, Val.isPure]
  | _, _, _, _, h, .pair v w => by
    simp only [Val.subst, Val.isPure, Val.proof_isPure_subst h v, Val.proof_isPure_subst h w]
  | _, _, _, _, h, .pop p v => by
    simp only [Val.subst, Val.isPure, Val.proof_isPure_subst h v]
  | _, _, _, _, h, .inl v => by
    simp only [Val.subst, Val.isPure, Val.proof_isPure_subst h v]
  | _, _, _, _, h, .inr v => by
    simp only [Val.subst, Val.isPure, Val.proof_isPure_subst h v]
  | _, _, _, _, h, .llam t => by
    simp only [Val.subst, Val.isPure, Cmp.proof_isPure_subst h t]
  | _, _, _, _, h, .let_ v w => by
    simp only [Val.subst, Val.isPure, Val.proof_isPure_subst h v, Val.proof_isPure_subst (Subst.proof_isPure_lift h) w]
  | _, _, _, _, h, .letpair v w => by
    simp only [Val.subst, Val.isPure, Val.proof_isPure_subst h v, Val.proof_isPure_subst (Subst.proof_isPure_lift (Subst.proof_isPure_lift h)) w]
  | _, _, _, _, h, .case v w₁ w₂ => by
    simp only [Val.subst, Val.isPure, Val.proof_isPure_subst h v, Val.proof_isPure_subst (Subst.proof_isPure_lift h) w₁, Val.proof_isPure_subst (Subst.proof_isPure_lift h) w₂]
  | _, _, _, _, h, .abort v => by
    simp only [Val.subst, Val.isPure, Val.proof_isPure_subst h v]
theorem Cmp.proof_isPure_subst : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {σ : Subst Γ Γ'}
    (_ : ∀ (B : VTy S.Base) (x : Var Γ B), (σ x).isPure = true) (t : Cmp S Γ Δ P),
    (t.subst σ).isPure = t.isPure
  | _, _, _, _, _, h, .let_ v t => by
    simp only [Cmp.subst, Cmp.isPure, Val.proof_isPure_subst h v, Cmp.proof_isPure_subst (Subst.proof_isPure_lift h) t]
  | _, _, _, _, _, h, .letpair v t => by
    simp only [Cmp.subst, Cmp.isPure, Val.proof_isPure_subst h v, Cmp.proof_isPure_subst (Subst.proof_isPure_lift (Subst.proof_isPure_lift h)) t]
  | _, _, _, _, _, h, .case v t₁ t₂ => by
    simp only [Cmp.subst, Cmp.isPure, Val.proof_isPure_subst h v, Cmp.proof_isPure_subst (Subst.proof_isPure_lift h) t₁, Cmp.proof_isPure_subst (Subst.proof_isPure_lift h) t₂]
  | _, _, _, _, _, h, .abort v => by
    simp only [Cmp.subst, Cmp.isPure, Val.proof_isPure_subst h v]
  | _, _, _, _, _, h, .stoup => by
    simp only [Cmp.subst, Cmp.isPure]
  | _, _, _, _, _, h, .lapp v t => by
    simp only [Cmp.subst, Cmp.isPure]
  | _, _, _, _, _, h, .slet t u => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t, Cmp.proof_isPure_subst h u]
  | _, _, _, _, _, h, .star => by
    simp only [Cmp.subst, Cmp.isPure]
  | _, _, _, _, _, h, .letstar t u => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t, Cmp.proof_isPure_subst h u]
  | _, _, _, _, _, h, .tens v t => by
    simp only [Cmp.subst, Cmp.isPure, Val.proof_isPure_subst h v, Cmp.proof_isPure_subst h t]
  | _, _, _, _, _, h, .lettens t u => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t, Cmp.proof_isPure_subst (Subst.proof_isPure_lift h) u]
  | _, _, _, _, _, h, .lam t => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst (Subst.proof_isPure_lift h) t]
  | _, _, _, _, _, h, .app t v => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t, Val.proof_isPure_subst h v]
  | _, _, _, _, _, h, .pair t u => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t, Cmp.proof_isPure_subst h u]
  | _, _, _, _, _, h, .fst t => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t]
  | _, _, _, _, _, h, .snd t => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t]
  | _, _, _, _, _, h, .top => by
    simp only [Cmp.subst, Cmp.isPure]
  | _, _, _, _, _, h, .inl t => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t]
  | _, _, _, _, _, h, .inr t => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t]
  | _, _, _, _, _, h, .match_ t u₁ u₂ => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t, Cmp.proof_isPure_subst h u₁, Cmp.proof_isPure_subst h u₂]
  | _, _, _, _, _, h, .absurd t => by
    simp only [Cmp.subst, Cmp.isPure, Cmp.proof_isPure_subst h t]
  | _, _, _, _, _, h, .opd f v => by
    simp only [Cmp.subst, Cmp.isPure]
  | _, _, _, _, _, h, .opl f v t => by
    simp only [Cmp.subst, Cmp.isPure]
  | _, _, _, _, _, h, .iter s t => by
    simp only [Cmp.subst, Cmp.isPure]
  | _, _, _, _, _, h, .fix s t => by
    simp only [Cmp.subst, Cmp.isPure]
end

theorem Cmp.proof_isPure_ssubst : ∀ {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base}
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P), u.isPure = true → t.isPure = true →
    (u.ssubst t).isPure = true
  | _, _, _, _, .let_ v u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ren, Cmp.proof_isPure_ssubst u t.wk]
  | _, _, _, _, .letpair v u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ren, Cmp.proof_isPure_ssubst u (t.ren (Ren.wk.comp Ren.wk))]
  | _, _, _, _, .case v u u', t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ren, Cmp.proof_isPure_ssubst u t.wk, Cmp.proof_isPure_ssubst u' t.wk]
  | _, _, _, _, .abort v, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure]
  | _, _, _, _, .stoup, t, hu, ht => by
    simp_all [Cmp.isPure]
  | _, _, _, _, .lapp v u, t, hu, ht => by
    simp_all [Cmp.isPure]
  | _, _, _, _, .slet u u', t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .letstar u u', t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .tens v u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .lettens u u', t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .lam u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ren, Cmp.proof_isPure_ssubst u t.wk]
  | _, _, _, _, .app u v, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .pair u u', t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t, Cmp.proof_isPure_ssubst u' t]
  | _, _, _, _, .fst u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .snd u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .top, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure]
  | _, _, _, _, .inl u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .inr u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .match_ u u₁ u₂, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .absurd u, t, hu, ht => by
    simp_all [Cmp.ssubst, Cmp.isPure, Cmp.proof_isPure_ssubst u t]
  | _, _, _, _, .opl f v u, t, hu, ht => by
    simp_all [Cmp.isPure]
  | _, _, _, _, .iter r b, t, hu, ht => by
    simp_all [Cmp.isPure]
  | _, _, _, _, .fix r b, t, hu, ht => by
    simp_all [Cmp.isPure]

/-- Push a renaming through the term formers and the substitutions of the rules. -/
local macro "eec_ren_simp" : tactic =>
  `(tactic| simp only [Val.ren, Cmp.ren, Ren.lift_z, Cmp.ssubst_ren, Val.subst₁_ren,
    Cmp.subst₁_ren, Val.subst₂_ren, Cmp.subst₂_ren, Val.substTop_ren, Cmp.substTop_ren,
    Val.subst_pair_ren, Cmp.subst_pair_ren, Cmp.wk_ren_lift])

mutual
theorem VEq.proof_ren {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ')
    {v v' : Val S Γ A}, VEq U v v' → VEq U (v.ren ρ) (v'.ren ρ)
  | _, _, _, ρ, _, _, .refl _ => .refl _
  | _, _, _, ρ, _, _, .symm h => .symm (VEq.proof_ren hU ρ h)
  | _, _, _, ρ, _, _, .trans h h' => .trans (VEq.proof_ren hU ρ h) (VEq.proof_ren hU ρ h')
  | _, _, _, ρ, _, _, .pair_congr h1 h2 => by
    eec_ren_simp
    exact .pair_congr (VEq.proof_ren hU ρ h1) (VEq.proof_ren hU ρ h2)
  | _, _, _, ρ, _, _, .pop_congr p h1 => by
    eec_ren_simp
    exact .pop_congr p (VEq.proof_ren hU ρ h1)
  | _, _, _, ρ, _, _, .inl_congr h1 => by
    eec_ren_simp
    exact .inl_congr (VEq.proof_ren hU ρ h1)
  | _, _, _, ρ, _, _, .inr_congr h1 => by
    eec_ren_simp
    exact .inr_congr (VEq.proof_ren hU ρ h1)
  | _, _, _, ρ, _, _, .llam_congr h1 => by
    eec_ren_simp
    exact .llam_congr (CEq.proof_ren hU ρ h1)
  | _, _, _, ρ, _, _, .let_congr h1 h2 => by
    eec_ren_simp
    exact .let_congr (VEq.proof_ren hU ρ h1) (VEq.proof_ren hU ρ.lift h2)
  | _, _, _, ρ, _, _, .letpair_congr h1 h2 => by
    eec_ren_simp
    exact .letpair_congr (VEq.proof_ren hU ρ h1) (VEq.proof_ren hU ρ.lift.lift h2)
  | _, _, _, ρ, _, _, .case_congr h1 h2 h3 => by
    eec_ren_simp
    exact .case_congr (VEq.proof_ren hU ρ h1) (VEq.proof_ren hU ρ.lift h2) (VEq.proof_ren hU ρ.lift h3)
  | _, _, _, ρ, _, _, .abort_congr h1 => by
    eec_ren_simp
    exact .abort_congr (VEq.proof_ren hU ρ h1)
  | _, _, _, ρ, _, _, .lolli_eta a1 => by
    eec_ren_simp
    exact .lolli_eta _
  | _, _, _, ρ, _, _, .pair_beta a1 a2 a3 => by
    eec_ren_simp
    exact .pair_beta _ _ _
  | _, _, _, ρ, _, _, .pair_eta a1 a2 => by
    eec_ren_simp
    exact .pair_eta _ _
  | _, _, _, ρ, _, _, .case_beta_l a1 a2 a3 => by
    eec_ren_simp
    exact .case_beta_l _ _ _
  | _, _, _, ρ, _, _, .case_beta_r a1 a2 a3 => by
    eec_ren_simp
    exact .case_beta_r _ _ _
  | _, _, _, ρ, _, _, .case_eta a1 a2 => by
    eec_ren_simp
    exact .case_eta _ _
  | _, _, _, ρ, _, _, .zero_eta a1 a2 => by
    eec_ren_simp
    exact .zero_eta _ _
  | _, _, _, ρ, _, _, .unit_eta a1 => by
    eec_ren_simp
    exact .unit_eta _
  | _, _, _, ρ, _, _, .let_beta a1 a2 => by
    eec_ren_simp
    exact .let_beta _ _
theorem CEq.proof_ren {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base}
    (ρ : Ren Γ Γ') {t t' : Cmp S Γ Δ P}, CEq U t t' → CEq U (t.ren ρ) (t'.ren ρ)
  | _, _, _, _, ρ, _, _, .refl _ => .refl _
  | _, _, _, _, ρ, _, _, .symm h => .symm (CEq.proof_ren hU ρ h)
  | _, _, _, _, ρ, _, _, .trans h h' => .trans (CEq.proof_ren hU ρ h) (CEq.proof_ren hU ρ h')
  | _, _, _, _, ρ, _, _, .let_congr h1 h2 => by
    eec_ren_simp
    exact .let_congr (VEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ.lift h2)
  | _, _, _, _, ρ, _, _, .letpair_congr h1 h2 => by
    eec_ren_simp
    exact .letpair_congr (VEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ.lift.lift h2)
  | _, _, _, _, ρ, _, _, .case_congr h1 h2 h3 => by
    eec_ren_simp
    exact .case_congr (VEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ.lift h2) (CEq.proof_ren hU ρ.lift h3)
  | _, _, _, _, ρ, _, _, .abort_congr h1 => by
    eec_ren_simp
    exact .abort_congr (VEq.proof_ren hU ρ h1)
  | _, _, _, _, ρ, _, _, .lapp_congr h1 h2 => by
    eec_ren_simp
    exact .lapp_congr (VEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .slet_congr h1 h2 => by
    eec_ren_simp
    exact .slet_congr (CEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .letstar_congr h1 h2 => by
    eec_ren_simp
    exact .letstar_congr (CEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .tens_congr h1 h2 => by
    eec_ren_simp
    exact .tens_congr (VEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .lettens_congr h1 h2 => by
    eec_ren_simp
    exact .lettens_congr (CEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ.lift h2)
  | _, _, _, _, ρ, _, _, .lam_congr h1 => by
    eec_ren_simp
    exact .lam_congr (CEq.proof_ren hU ρ.lift h1)
  | _, _, _, _, ρ, _, _, .app_congr h1 h2 => by
    eec_ren_simp
    exact .app_congr (CEq.proof_ren hU ρ h1) (VEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .pair_congr h1 h2 => by
    eec_ren_simp
    exact .pair_congr (CEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .fst_congr h1 => by
    eec_ren_simp
    exact .fst_congr (CEq.proof_ren hU ρ h1)
  | _, _, _, _, ρ, _, _, .snd_congr h1 => by
    eec_ren_simp
    exact .snd_congr (CEq.proof_ren hU ρ h1)
  | _, _, _, _, ρ, _, _, .inl_congr h1 => by
    eec_ren_simp
    exact .inl_congr (CEq.proof_ren hU ρ h1)
  | _, _, _, _, ρ, _, _, .inr_congr h1 => by
    eec_ren_simp
    exact .inr_congr (CEq.proof_ren hU ρ h1)
  | _, _, _, _, ρ, _, _, .match_congr h1 h2 h3 => by
    eec_ren_simp
    exact .match_congr (CEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2) (CEq.proof_ren hU ρ h3)
  | _, _, _, _, ρ, _, _, .absurd_congr h1 => by
    eec_ren_simp
    exact .absurd_congr (CEq.proof_ren hU ρ h1)
  | _, _, _, _, ρ, _, _, .opd_congr f h1 => by
    eec_ren_simp
    exact .opd_congr f (VEq.proof_ren hU ρ h1)
  | _, _, _, _, ρ, _, _, .opl_congr f h1 h2 => by
    eec_ren_simp
    exact .opl_congr f (VEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .iter_congr h1 h2 => by
    eec_ren_simp
    exact .iter_congr (CEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .fix_congr h1 h2 => by
    eec_ren_simp
    exact .fix_congr (CEq.proof_ren hU ρ h1) (CEq.proof_ren hU ρ h2)
  | _, _, _, _, ρ, _, _, .lolli_beta a1 a2 => by
    eec_ren_simp
    exact .lolli_beta _ _
  | _, _, _, _, ρ, _, _, .one_beta a1 => by
    eec_ren_simp
    exact .one_beta _
  | _, _, _, _, ρ, _, _, .one_eta a1 a2 => by
    eec_ren_simp
    exact .one_eta _ _
  | _, _, _, _, ρ, _, _, .tens_beta a1 a2 a3 => by
    eec_ren_simp
    exact .tens_beta _ _ _
  | _, _, _, _, ρ, _, _, .tens_eta a1 a2 => by
    eec_ren_simp
    exact .tens_eta _ _
  | _, _, _, _, ρ, _, _, .arr_beta a1 a2 => by
    eec_ren_simp
    exact .arr_beta _ _
  | _, _, _, _, ρ, _, _, .arr_eta a1 => by
    eec_ren_simp
    exact .arr_eta _
  | _, _, _, _, ρ, _, _, .fst_pair a1 a2 => by
    eec_ren_simp
    exact .fst_pair _ _
  | _, _, _, _, ρ, _, _, .snd_pair a1 a2 => by
    eec_ren_simp
    exact .snd_pair _ _
  | _, _, _, _, ρ, _, _, .with_eta a1 => by
    eec_ren_simp
    exact .with_eta _
  | _, _, _, _, ρ, _, _, .top_eta a1 => by
    eec_ren_simp
    exact .top_eta _
  | _, _, _, _, ρ, _, _, .match_beta_l a1 a2 a3 => by
    eec_ren_simp
    exact .match_beta_l _ _ _
  | _, _, _, _, ρ, _, _, .match_beta_r a1 a2 a3 => by
    eec_ren_simp
    exact .match_beta_r _ _ _
  | _, _, _, _, ρ, _, _, .match_eta a1 a2 => by
    eec_ren_simp
    exact .match_eta _ _
  | _, _, _, _, ρ, _, _, .empty_eta a1 a2 => by
    eec_ren_simp
    exact .empty_eta _ _
  | _, _, _, _, ρ, _, _, .pair_beta a1 a2 a3 => by
    eec_ren_simp
    exact .pair_beta _ _ _
  | _, _, _, _, ρ, _, _, .pair_eta a1 a2 => by
    eec_ren_simp
    exact .pair_eta _ _
  | _, _, _, _, ρ, _, _, .case_beta_l a1 a2 a3 => by
    eec_ren_simp
    exact .case_beta_l _ _ _
  | _, _, _, _, ρ, _, _, .case_beta_r a1 a2 a3 => by
    eec_ren_simp
    exact .case_beta_r _ _ _
  | _, _, _, _, ρ, _, _, .case_eta a1 a2 => by
    eec_ren_simp
    exact .case_eta _ _
  | _, _, _, _, ρ, _, _, .zero_eta a1 a2 => by
    eec_ren_simp
    exact .zero_eta _ _
  | _, _, _, _, ρ, _, _, .let_beta a1 a2 => by
    eec_ren_simp
    exact .let_beta _ _
  | _, _, _, _, ρ, _, _, .slet_beta a1 a2 => by
    eec_ren_simp
    exact .slet_beta _ _
  | _, _, _, _, ρ, _, _, .iter_beta a1 a2 => by
    eec_ren_simp
    exact .iter_beta _ _
  | _, _, _, _, ρ, _, _, .iter_nat a1 a2 a3 => by
    eec_ren_simp
    exact .iter_nat _ _ _
  | _, _, _, _, ρ, _, _, .iter_codiag a1 a2 => by
    eec_ren_simp
    exact .iter_codiag _ _
  | _, _, _, _, ρ, _, _, .fix_beta a1 a2 => by
    eec_ren_simp
    exact .fix_beta _ _
  | _, _, _, _, ρ, _, _, .fix_nat a1 a2 a3 => by
    eec_ren_simp
    exact .fix_nat _ _ _
  | _, _, _, _, ρ, _, _, .fix_diag a1 a2 => by
    eec_ren_simp
    exact .fix_diag _ _
  | _, _, _, _, ρ, _, _, .iter_unif s h t t' hh hp => by
    have ih := CEq.proof_ren hU ρ hp
    simp only [Cmp.ren, Cmp.ssubst_ren] at ih ⊢
    exact .iter_unif _ _ _ _ (hU.ret_ren ρ h hh) ih
  | _, _, _, _, ρ, _, _, .fix_unif s h t t' hh hp => by
    have ih := CEq.proof_ren hU ρ hp
    simp only [Cmp.ren, Cmp.ssubst_ren] at ih ⊢
    exact .fix_unif _ _ _ _ (hU.lab_ren ρ h hh) ih
end

section Stoup

variable {U : Side S} {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base}

theorem CEq.proof_ssubst_right (e : Cmp S Γ (some P) Q) {s s' : Cmp S Γ Δ P} (h : CEq U s s') :
    CEq U (e.ssubst s) (e.ssubst s') :=
  (CEq.slet_beta s e).symm.trans ((CEq.slet_congr h (.refl e)).trans (.slet_beta s' e))

end Stoup

theorem CEq.proof_subst {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S}
    {P : CTy S.Base} (σ : Subst Γ Γ') {e e' : Cmp S Γ Δ P}, CEq U e e' →
    CEq U (e.subst σ) (e'.subst σ)
  | [], Γ', _, _, σ, e, e', h => by
    rw [Subst.eq_ofRen_nil σ, Cmp.subst_ofRen, Cmp.subst_ofRen]
    exact h.proof_ren hU _
  | A :: Γ, Γ', Δ, P, σ, e, e', h => by
    have key : ∀ e : Cmp S (A :: Γ) Δ P,
        CEq U (.app (.lam (e.subst σ.tail.lift)) (σ .z)) (e.subst σ) := by
      intro e
      have h₁ := CEq.arr_beta (U := U) (e.subst σ.tail.lift) (σ .z)
      rwa [Cmp.subst_lift_subst₁, Subst.cons_tail] at h₁
    have ih := CEq.proof_subst hU σ.tail (CEq.lam_congr h)
    simp only [Cmp.subst] at ih
    exact (key e).symm.trans ((CEq.app_congr ih (.refl _)).trans (key e'))

/-- Push a substitution through the term formers and the substitutions of the rules. -/
local macro "eec_subst_simp" : tactic =>
  `(tactic| simp only [Val.subst, Cmp.subst, Subst.lift_z, Cmp.ssubst_subst, Val.subst₁_subst,
    Cmp.subst₁_subst, Val.subst₂_subst, Cmp.subst₂_subst, Val.substTop_subst,
    Cmp.substTop_subst, Val.subst_pair_subst, Cmp.subst_pair_subst, Cmp.wk_subst_lift])

theorem VEq.proof_subst {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base}
    (σ : Subst Γ Γ') {v v' : Val S Γ A}, VEq U v v' → VEq U (v.subst σ) (v'.subst σ)
  | _, _, _, σ, _, _, .refl _ => .refl _
  | _, _, _, σ, _, _, .symm h => .symm (VEq.proof_subst hU σ h)
  | _, _, _, σ, _, _, .trans h h' => .trans (VEq.proof_subst hU σ h) (VEq.proof_subst hU σ h')
  | _, _, _, σ, _, _, .pair_congr h1 h2 => by
    eec_subst_simp
    exact .pair_congr (VEq.proof_subst hU σ h1) (VEq.proof_subst hU σ h2)
  | _, _, _, σ, _, _, .pop_congr p h1 => by
    eec_subst_simp
    exact .pop_congr p (VEq.proof_subst hU σ h1)
  | _, _, _, σ, _, _, .inl_congr h1 => by
    eec_subst_simp
    exact .inl_congr (VEq.proof_subst hU σ h1)
  | _, _, _, σ, _, _, .inr_congr h1 => by
    eec_subst_simp
    exact .inr_congr (VEq.proof_subst hU σ h1)
  | _, _, _, σ, _, _, .llam_congr h1 => by
    eec_subst_simp
    exact .llam_congr (CEq.proof_subst hU σ h1)
  | _, _, _, σ, _, _, .let_congr h1 h2 => by
    eec_subst_simp
    exact .let_congr (VEq.proof_subst hU σ h1) (VEq.proof_subst hU σ.lift h2)
  | _, _, _, σ, _, _, .letpair_congr h1 h2 => by
    eec_subst_simp
    exact .letpair_congr (VEq.proof_subst hU σ h1) (VEq.proof_subst hU σ.lift.lift h2)
  | _, _, _, σ, _, _, .case_congr h1 h2 h3 => by
    eec_subst_simp
    exact .case_congr (VEq.proof_subst hU σ h1) (VEq.proof_subst hU σ.lift h2) (VEq.proof_subst hU σ.lift h3)
  | _, _, _, σ, _, _, .abort_congr h1 => by
    eec_subst_simp
    exact .abort_congr (VEq.proof_subst hU σ h1)
  | _, _, _, σ, _, _, .lolli_eta a1 => by
    eec_subst_simp
    exact .lolli_eta _
  | _, _, _, σ, _, _, .pair_beta a1 a2 a3 => by
    eec_subst_simp
    exact .pair_beta _ _ _
  | _, _, _, σ, _, _, .pair_eta a1 a2 => by
    eec_subst_simp
    exact .pair_eta _ _
  | _, _, _, σ, _, _, .case_beta_l a1 a2 a3 => by
    eec_subst_simp
    exact .case_beta_l _ _ _
  | _, _, _, σ, _, _, .case_beta_r a1 a2 a3 => by
    eec_subst_simp
    exact .case_beta_r _ _ _
  | _, _, _, σ, _, _, .case_eta a1 a2 => by
    eec_subst_simp
    exact .case_eta _ _
  | _, _, _, σ, _, _, .zero_eta a1 a2 => by
    eec_subst_simp
    exact .zero_eta _ _
  | _, _, _, σ, _, _, .unit_eta a1 => by
    eec_subst_simp
    exact .unit_eta _
  | _, _, _, σ, _, _, .let_beta a1 a2 => by
    eec_subst_simp
    exact .let_beta _ _

theorem Subst.proof_lift_veq {U : Side S} (hU : U.Stable) {Γ Γ' : Ctx S} {A : VTy S.Base}
    {σ τ : Subst Γ Γ'} (h : ∀ (B : VTy S.Base) (x : Var Γ B), VEq U (σ x) (τ x)) :
    ∀ (B : VTy S.Base) (x : Var (A :: Γ) B), VEq U (σ.lift x) (τ.lift x)
  | _, .z => .refl _
  | _, .s x => (h _ x).proof_ren hU _

mutual
theorem Val.proof_subst_congr {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base}
    {σ τ : Subst Γ Γ'} (_ : ∀ (B : VTy S.Base) (x : Var Γ B), VEq U (σ x) (τ x))
    (v : Val S Γ A), VEq U (v.subst σ) (v.subst τ)
  | _, _, _, _, _, h, .var x => h _ x
  | _, _, _, _, _, h, .unit => .refl _
  | _, _, _, _, _, h, .pair v w => by
    simp only [Val.subst]
    exact .pair_congr (Val.proof_subst_congr hU h v) (Val.proof_subst_congr hU h w)
  | _, _, _, _, _, h, .pop p v => by
    simp only [Val.subst]
    exact .pop_congr p (Val.proof_subst_congr hU h v)
  | _, _, _, _, _, h, .inl v => by
    simp only [Val.subst]
    exact .inl_congr (Val.proof_subst_congr hU h v)
  | _, _, _, _, _, h, .inr v => by
    simp only [Val.subst]
    exact .inr_congr (Val.proof_subst_congr hU h v)
  | _, _, _, _, _, h, .llam t => by
    simp only [Val.subst]
    exact .llam_congr (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, h, .let_ v w => by
    simp only [Val.subst]
    exact .let_congr (Val.proof_subst_congr hU h v) (Val.proof_subst_congr hU (Subst.proof_lift_veq hU h) w)
  | _, _, _, _, _, h, .letpair v w => by
    simp only [Val.subst]
    exact .letpair_congr (Val.proof_subst_congr hU h v) (Val.proof_subst_congr hU (Subst.proof_lift_veq hU (Subst.proof_lift_veq hU h)) w)
  | _, _, _, _, _, h, .case v w₁ w₂ => by
    simp only [Val.subst]
    exact .case_congr (Val.proof_subst_congr hU h v) (Val.proof_subst_congr hU (Subst.proof_lift_veq hU h) w₁) (Val.proof_subst_congr hU (Subst.proof_lift_veq hU h) w₂)
  | _, _, _, _, _, h, .abort v => by
    simp only [Val.subst]
    exact .abort_congr (Val.proof_subst_congr hU h v)
theorem Cmp.proof_subst_congr {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S}
    {P : CTy S.Base} {σ τ : Subst Γ Γ'}
    (_ : ∀ (B : VTy S.Base) (x : Var Γ B), VEq U (σ x) (τ x)) (t : Cmp S Γ Δ P),
    CEq U (t.subst σ) (t.subst τ)
  | _, _, _, _, _, _, h, .let_ v t => by
    simp only [Cmp.subst]
    exact .let_congr (Val.proof_subst_congr hU h v) (Cmp.proof_subst_congr hU (Subst.proof_lift_veq hU h) t)
  | _, _, _, _, _, _, h, .letpair v t => by
    simp only [Cmp.subst]
    exact .letpair_congr (Val.proof_subst_congr hU h v) (Cmp.proof_subst_congr hU (Subst.proof_lift_veq hU (Subst.proof_lift_veq hU h)) t)
  | _, _, _, _, _, _, h, .case v t₁ t₂ => by
    simp only [Cmp.subst]
    exact .case_congr (Val.proof_subst_congr hU h v) (Cmp.proof_subst_congr hU (Subst.proof_lift_veq hU h) t₁) (Cmp.proof_subst_congr hU (Subst.proof_lift_veq hU h) t₂)
  | _, _, _, _, _, _, h, .abort v => by
    simp only [Cmp.subst]
    exact .abort_congr (Val.proof_subst_congr hU h v)
  | _, _, _, _, _, _, h, .stoup => .refl _
  | _, _, _, _, _, _, h, .lapp v t => by
    simp only [Cmp.subst]
    exact .lapp_congr (Val.proof_subst_congr hU h v) (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .slet t u => by
    simp only [Cmp.subst]
    exact .slet_congr (Cmp.proof_subst_congr hU h t) (Cmp.proof_subst_congr hU h u)
  | _, _, _, _, _, _, h, .star => .refl _
  | _, _, _, _, _, _, h, .letstar t u => by
    simp only [Cmp.subst]
    exact .letstar_congr (Cmp.proof_subst_congr hU h t) (Cmp.proof_subst_congr hU h u)
  | _, _, _, _, _, _, h, .tens v t => by
    simp only [Cmp.subst]
    exact .tens_congr (Val.proof_subst_congr hU h v) (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .lettens t u => by
    simp only [Cmp.subst]
    exact .lettens_congr (Cmp.proof_subst_congr hU h t) (Cmp.proof_subst_congr hU (Subst.proof_lift_veq hU h) u)
  | _, _, _, _, _, _, h, .lam t => by
    simp only [Cmp.subst]
    exact .lam_congr (Cmp.proof_subst_congr hU (Subst.proof_lift_veq hU h) t)
  | _, _, _, _, _, _, h, .app t v => by
    simp only [Cmp.subst]
    exact .app_congr (Cmp.proof_subst_congr hU h t) (Val.proof_subst_congr hU h v)
  | _, _, _, _, _, _, h, .pair t u => by
    simp only [Cmp.subst]
    exact .pair_congr (Cmp.proof_subst_congr hU h t) (Cmp.proof_subst_congr hU h u)
  | _, _, _, _, _, _, h, .fst t => by
    simp only [Cmp.subst]
    exact .fst_congr (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .snd t => by
    simp only [Cmp.subst]
    exact .snd_congr (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .top => .refl _
  | _, _, _, _, _, _, h, .inl t => by
    simp only [Cmp.subst]
    exact .inl_congr (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .inr t => by
    simp only [Cmp.subst]
    exact .inr_congr (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .match_ t u₁ u₂ => by
    simp only [Cmp.subst]
    exact .match_congr (Cmp.proof_subst_congr hU h t) (Cmp.proof_subst_congr hU h u₁) (Cmp.proof_subst_congr hU h u₂)
  | _, _, _, _, _, _, h, .absurd t => by
    simp only [Cmp.subst]
    exact .absurd_congr (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .opd f v => by
    simp only [Cmp.subst]
    exact .opd_congr f (Val.proof_subst_congr hU h v)
  | _, _, _, _, _, _, h, .opl f v t => by
    simp only [Cmp.subst]
    exact .opl_congr f (Val.proof_subst_congr hU h v) (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .iter s t => by
    simp only [Cmp.subst]
    exact .iter_congr (Cmp.proof_subst_congr hU h s) (Cmp.proof_subst_congr hU h t)
  | _, _, _, _, _, _, h, .fix s t => by
    simp only [Cmp.subst]
    exact .fix_congr (Cmp.proof_subst_congr hU h s) (Cmp.proof_subst_congr hU h t)
end

section Commuting

variable {U : Side S} {Γ : Ctx S} {Δ : Stoup S}

theorem CEq.proof_ssubst_lettens {A : VTy S.Base} {P Q R : CTy S.Base} (e : Cmp S Γ (some Q) R)
    (s : Cmp S Γ Δ (.tensor A P)) (u : Cmp S (A :: Γ) (some P) Q) :
    CEq U (e.ssubst (.lettens s u)) (.lettens s (e.wk.ssubst u)) := by
  have h := CEq.tens_eta (U := U) s (e.ssubst (.lettens .stoup u))
  have h₁ : (e.ssubst (.lettens .stoup u)).ssubst s = e.ssubst (.lettens s u) := by
    rw [Cmp.ssubst_ssubst]; simp only [Cmp.ssubst]
  have h₂ : (e.ssubst (.lettens .stoup u)).wk.ssubst (.tens (.var .z) .stoup) =
      e.wk.ssubst (.lettens (.tens (.var .z) .stoup) u.wk₁) := by
    rw [Cmp.ssubst_wk, Cmp.ssubst_ssubst]; simp only [Cmp.ren, Cmp.ssubst]
  rw [h₁, h₂] at h
  refine h.symm.trans (.lettens_congr (.refl s) (CEq.proof_ssubst_right _ ?_))
  refine (CEq.tens_beta _ _ _).trans (.of_eq ?_)
  rw [Cmp.ssubst_stoup, Cmp.wk₁_subst₁_var]

theorem CEq.proof_ssubst_match {P Q Q' R : CTy S.Base} (e : Cmp S Γ (some Q') R)
    (s : Cmp S Γ Δ (.oplus P Q)) (u₁ : Cmp S Γ (some P) Q') (u₂ : Cmp S Γ (some Q) Q') :
    CEq U (e.ssubst (.match_ s u₁ u₂)) (.match_ s (e.ssubst u₁) (e.ssubst u₂)) := by
  have h := CEq.match_eta (U := U) s (e.ssubst (.match_ .stoup u₁ u₂))
  simp only [Cmp.ssubst_ssubst, Cmp.ssubst] at h
  refine h.symm.trans (.match_congr (.refl s) (CEq.proof_ssubst_right _ ?_) (CEq.proof_ssubst_right _ ?_))
  · exact (CEq.match_beta_l _ _ _).trans (.of_eq (Cmp.ssubst_stoup u₁))
  · exact (CEq.match_beta_r _ _ _).trans (.of_eq (Cmp.ssubst_stoup u₂))

theorem CEq.proof_ssubst_letpair {A B : VTy S.Base} {Q R : CTy S.Base} (e : Cmp S Γ (some Q) R)
    (v : Val S Γ (.prod A B)) (u : Cmp S (B :: A :: Γ) Δ Q) :
    CEq U (e.ssubst (.letpair v u)) (.letpair v ((e.ren (Ren.wk.comp Ren.wk)).ssubst u)) := by
  have h := CEq.pair_eta (U := U) v
    (e.wk.ssubst (.letpair (.var .z) (u.ren Ren.wk.lift.lift)))
  have h₁ : (e.wk.ssubst (.letpair (.var .z) (u.ren Ren.wk.lift.lift))).subst₁ v =
      e.ssubst (.letpair v u) := by
    rw [Cmp.wk_ssubst_subst₁]
    show e.ssubst (Cmp.subst _ _) = _
    simp only [Cmp.subst, Val.subst, Subst.cons_z, Cmp.wk₁₁_subst_cons_lift, Subst.lift_id,
      Cmp.subst_id]
  have h₂ : (e.wk.ssubst (.letpair (.var .z) (u.ren Ren.wk.lift.lift))).subst Subst.pair =
      (e.ren (Ren.wk.comp Ren.wk)).ssubst (.letpair (.pair (.var (.s .z)) (.var .z))
        ((u.ren Ren.wk.lift.lift).subst Subst.pair.lift.lift)) := by
    rw [Cmp.ssubst_subst, Cmp.wk_subst_pair]; rfl
  rw [h₁, h₂] at h
  refine h.symm.trans (.letpair_congr (.refl v) (CEq.proof_ssubst_right _ ?_))
  exact (CEq.pair_beta _ _ _).trans (.of_eq (Cmp.wk₁₁_subst_pair_subst₂ u))

theorem CEq.proof_ssubst_case {A B : VTy S.Base} {Q R : CTy S.Base} (e : Cmp S Γ (some Q) R)
    (v : Val S Γ (.sum A B)) (u₁ : Cmp S (A :: Γ) Δ Q) (u₂ : Cmp S (B :: Γ) Δ Q) :
    CEq U (e.ssubst (.case v u₁ u₂)) (.case v (e.wk.ssubst u₁) (e.wk.ssubst u₂)) := by
  have h := CEq.case_eta (U := U) v (e.wk.ssubst (.case (.var .z) u₁.wk₁ u₂.wk₁))
  have h₁ : (e.wk.ssubst (.case (.var .z) u₁.wk₁ u₂.wk₁)).subst₁ v =
      e.ssubst (.case v u₁ u₂) := by
    rw [Cmp.wk_ssubst_subst₁]
    show e.ssubst (Cmp.subst _ _) = _
    simp only [Cmp.subst, Val.subst, Subst.cons_z, Cmp.wk₁_subst_cons_lift, Subst.lift_id,
      Cmp.subst_id]
  have h₂ : ∀ {C : VTy S.Base} (i : Val S (C :: Γ) (.sum A B)),
      (e.wk.ssubst (.case (.var .z) u₁.wk₁ u₂.wk₁)).substTop i =
        e.wk.ssubst (.case i (u₁.subst Subst.wk.lift) (u₂.subst Subst.wk.lift)) := by
    intro C i
    show Cmp.subst _ _ = _
    rw [Cmp.ssubst_subst, Cmp.wk_subst_cons, Cmp.subst_wk]
    simp only [Cmp.subst, Val.subst, Subst.cons_z, Cmp.wk₁_subst_cons_lift]
  rw [h₁, h₂, h₂] at h
  refine h.symm.trans (.case_congr (.refl v) (CEq.proof_ssubst_right _ ?_) (CEq.proof_ssubst_right _ ?_))
  · refine (CEq.case_beta_l _ _ _).trans (.of_eq ?_)
    rw [Cmp.subst_lift_subst₁, Subst.wk_cons_var, Cmp.subst_id]
  · refine (CEq.case_beta_r _ _ _).trans (.of_eq ?_)
    rw [Cmp.subst_lift_subst₁, Subst.wk_cons_var, Cmp.subst_id]

end Commuting

end EEC

end SSA
