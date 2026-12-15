module

public import Silmaril.SSA.Krishnaswami.EEC.DualEqv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section


namespace SSA

namespace EEC

variable {S : Sig}

mutual
theorem Val.proof_isPure_dv : ∀ {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A),
    v.isPure = true → v.dv.isPure = true
  | _, _, .var x, _ => rfl
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, h => by
    simp only [Val.isPure, Bool.and_eq_true] at h
    simp only [Val.dv_pair, Val.isPure, Bool.and_eq_true]
    exact ⟨Val.proof_isPure_dv v h.1, Val.proof_isPure_dv w h.2⟩
  | _, _, .pop p v, h => by
    simp only [Val.isPure] at h
    simp only [Val.dv_pop, Val.isPure_popAt]
    exact Val.proof_isPure_dv v h
  | _, _, .inl v, h => by
    simp only [Val.isPure] at h
    simp only [Val.dv_inl, Val.isPure]
    exact Val.proof_isPure_dv v h
  | _, _, .inr v, h => by
    simp only [Val.isPure] at h
    simp only [Val.dv_inr, Val.isPure]
    exact Val.proof_isPure_dv v h
  | _, _, .llam t, h => by
    simp only [Val.isPure] at h
    simp only [Val.dv_llam, Val.isPure]
    exact Cmp.proof_isPure_dc t h
  | _, _, .let_ v w, h => by
    simp only [Val.isPure, Bool.and_eq_true] at h
    simp only [Val.dv_let, Val.isPure, Bool.and_eq_true]
    exact ⟨Val.proof_isPure_dv v h.1, Val.proof_isPure_dv w h.2⟩
  | _, _, .letpair v w, h => by
    simp only [Val.isPure, Bool.and_eq_true] at h
    simp only [Val.dv_letpair, Val.isPure, Bool.and_eq_true]
    exact ⟨Val.proof_isPure_dv v h.1, Val.proof_isPure_dv w h.2⟩
  | _, _, .case v w w', h => by
    simp only [Val.isPure, Bool.and_eq_true] at h
    simp only [Val.dv_case, Val.isPure, Bool.and_eq_true]
    exact ⟨⟨Val.proof_isPure_dv v h.1.1, Val.proof_isPure_dv w h.1.2⟩, Val.proof_isPure_dv w' h.2⟩
  | _, _, .abort v, h => by
    simp only [Val.isPure] at h
    simp only [Val.dv_abort, Val.isPure]
    exact Val.proof_isPure_dv v h
theorem Cmp.proof_isPure_dc : ∀ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    t.isPure = true → t.dc.isPure = true
  | _, _, _, .let_ v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    simp only [Cmp.dc_let, Cmp.isPure, Bool.and_eq_true]
    exact ⟨Val.proof_isPure_dv v h.1, Cmp.proof_isPure_dc t h.2⟩
  | _, _, _, .letpair v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    simp only [Cmp.dc_letpair, Cmp.isPure, Bool.and_eq_true]
    exact ⟨Val.proof_isPure_dv v h.1, Cmp.proof_isPure_dc t h.2⟩
  | _, _, _, .case v t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    simp only [Cmp.dc_case, Cmp.isPure, Bool.and_eq_true]
    exact ⟨⟨Val.proof_isPure_dv v h.1.1, Cmp.proof_isPure_dc t h.1.2⟩, Cmp.proof_isPure_dc u h.2⟩
  | _, _, _, .abort v, h => by
    simp only [Cmp.isPure] at h
    simp only [Cmp.dc_abort, Cmp.isPure]
    exact Val.proof_isPure_dv v h
  | _, _, _, .stoup, _ => rfl
  | _, _, _, .lapp v t, h => by
    simp [Cmp.isPure] at h
  | _, _, _, .slet t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    simp only [Cmp.dc_slet, Cmp.isPure, Bool.and_eq_true]
    exact ⟨Cmp.proof_isPure_dc u h.2, Cmp.proof_isPure_dc t h.1⟩
  | _, _, _, .star, _ => rfl
  | _, _, _, .letstar t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h.1) (Cmp.proof_isPure_dc u h.2)
  | _, _, _, .tens v t, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h.2)
      (by simp only [Cmp.isPure, Bool.true_and]; exact Val.proof_isPure_dv v h.1)
  | _, _, _, .lettens t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h.1)
      (by simp only [Cmp.isPure]; exact Cmp.proof_isPure_dc u h.2)
  | _, _, _, .lam t, h => by
    simp only [Cmp.isPure] at h
    simp only [Cmp.dc_lam, Cmp.isPure, Bool.true_and]
    exact Cmp.proof_isPure_dc t h
  | _, _, _, .app t v, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h.1)
      (by simp only [Cmp.isPure, Bool.and_true]; exact Val.proof_isPure_dv v h.2)
  | _, _, _, .pair t u, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    simp only [Cmp.dc_pair, Cmp.isPure, Bool.true_and, Bool.and_eq_true]
    exact ⟨Cmp.proof_isPure_dc t h.1, Cmp.proof_isPure_dc u h.2⟩
  | _, _, _, .fst t, h => by
    simp only [Cmp.isPure] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h) rfl
  | _, _, _, .snd t, h => by
    simp only [Cmp.isPure] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h) rfl
  | _, _, _, .top, _ => rfl
  | _, _, _, .inl t, h => by
    simp only [Cmp.isPure] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h) rfl
  | _, _, _, .inr t, h => by
    simp only [Cmp.isPure] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h) rfl
  | _, _, _, .match_ t u₁ u₂, h => by
    simp only [Cmp.isPure, Bool.and_eq_true] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h.1.1)
      (by simp only [Cmp.isPure, Bool.and_eq_true]
          exact ⟨Cmp.proof_isPure_dc u₁ h.1.2, Cmp.proof_isPure_dc u₂ h.2⟩)
  | _, _, _, .absurd t, h => by
    simp only [Cmp.isPure] at h
    exact Cmp.isPure_ssubst _ _ (Cmp.proof_isPure_dc t h) rfl
  | _, _, _, .opd f v, h => by
    simp [Cmp.isPure] at h
  | _, _, _, .opl f v t, h => by
    simp [Cmp.isPure] at h
  | _, _, _, .iter s t, h => by
    simp [Cmp.isPure] at h
  | _, _, _, .fix s t, h => by
    simp [Cmp.isPure] at h
end

mutual
theorem VEq.proof_dv {U U' : Side S} (hU : U.Dual U') : ∀ {Γ : Ctx S} {A : VTy S.Base}
    {v v' : Val S Γ A}, VEq U v v' → VEq U' v.dv v'.dv
  | _, _, _, _, .refl _ => .refl _
  | _, _, _, _, .symm h => .symm (VEq.proof_dv hU h)
  | _, _, _, _, .trans h h' => .trans (VEq.proof_dv hU h) (VEq.proof_dv hU h')
  -- congruence
  | _, _, _, _, .pair_congr h1 h2 => .pair_congr (VEq.proof_dv hU h1) (VEq.proof_dv hU h2)
  | _, _, _, _, .pop_congr p h1 => VEq.popAt_congr U' p _ _ (VEq.proof_dv hU h1)
  | _, _, _, _, .inl_congr h1 => .inl_congr (VEq.proof_dv hU h1)
  | _, _, _, _, .inr_congr h1 => .inr_congr (VEq.proof_dv hU h1)
  | _, _, _, _, .llam_congr h1 => .llam_congr (CEq.proof_dc hU h1)
  | _, _, _, _, .let_congr h1 h2 => .let_congr (VEq.proof_dv hU h1) (VEq.proof_dv hU h2)
  | _, _, _, _, .letpair_congr h1 h2 => .letpair_congr (VEq.proof_dv hU h1) (VEq.proof_dv hU h2)
  | _, _, _, _, .case_congr h1 h2 h3 =>
    .case_congr (VEq.proof_dv hU h1) (VEq.proof_dv hU h2) (VEq.proof_dv hU h3)
  | _, _, _, _, .abort_congr h1 => .abort_congr (VEq.proof_dv hU h1)
  -- ⊸-η: `(λ°z. v[z])ᵛ ≡ λ°k. vᵛ[k] = vᵛ`
  | _, _, _, _, .lolli_eta v => by
    simp only [Val.dv_llam, Cmp.dc_lapp, Cmp.dc_stoup, Cmp.stoup_ssubst]
    exact .lolli_eta _
  -- data: each rule is translated to an instance of itself, by 7.4(a)
  | _, _, _, _, .pair_beta v w e => by
    simp only [Val.dv_letpair, Val.dv_pair, Val.dv_subst₂]
    exact .pair_beta _ _ _
  | _, _, _, _, .pair_eta v e => by
    simp only [Val.dv_letpair, Val.dv_subst_pair, Val.dv_subst₁]
    exact .pair_eta _ _
  | _, _, _, _, .case_beta_l v e e' => by
    simp only [Val.dv_case, Val.dv_inl, Val.dv_subst₁]
    exact .case_beta_l _ _ _
  | _, _, _, _, .case_beta_r v e e' => by
    simp only [Val.dv_case, Val.dv_inr, Val.dv_subst₁]
    exact .case_beta_r _ _ _
  | _, _, _, _, .case_eta v e => by
    simp only [Val.dv_case, Val.dv_substTop, Val.dv_inl, Val.dv_inr, Val.dv_var, Var.dv_z,
      Val.dv_subst₁]
    exact .case_eta _ _
  | _, _, _, _, .zero_eta v e => by
    simp only [Val.dv_abort, Val.dv_subst₁]
    exact .zero_eta _ _
  | _, _, _, _, .unit_eta v => .unit_eta _
  | _, _, _, _, .let_beta v e => by
    simp only [Val.dv_let, Val.dv_subst₁]
    exact .let_beta _ _
theorem CEq.proof_dc {U U' : Side S} (hU : U.Dual U') : ∀ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base}
    {t t' : Cmp S Γ Δ P}, CEq U t t' → CEq U' t.dc t'.dc
  | _, _, _, _, _, .refl _ => .refl _
  | _, _, _, _, _, .symm h => .symm (CEq.proof_dc hU h)
  | _, _, _, _, _, .trans h h' => .trans (CEq.proof_dc hU h) (CEq.proof_dc hU h')
  -- congruence: by congruence and 7.2(a)
  | _, _, _, _, _, .let_congr h1 h2 => .let_congr (VEq.proof_dv hU h1) (CEq.proof_dc hU h2)
  | _, _, _, _, _, .letpair_congr h1 h2 => .letpair_congr (VEq.proof_dv hU h1) (CEq.proof_dc hU h2)
  | _, _, _, _, _, .case_congr h1 h2 h3 =>
    .case_congr (VEq.proof_dv hU h1) (CEq.proof_dc hU h2) (CEq.proof_dc hU h3)
  | _, _, _, _, _, .abort_congr h1 => .abort_congr (VEq.proof_dv hU h1)
  | _, _, _, _, _, .lapp_congr h1 h2 =>
    CEq.ssubst_congr (CEq.proof_dc hU h2) (.lapp_congr (VEq.proof_dv hU h1) (.refl _))
  | _, _, _, _, _, .slet_congr h1 h2 => .slet_congr (CEq.proof_dc hU h2) (CEq.proof_dc hU h1)
  | _, _, _, _, _, .letstar_congr h1 h2 => CEq.ssubst_congr (CEq.proof_dc hU h1) (CEq.proof_dc hU h2)
  | _, _, _, _, _, .tens_congr h1 h2 =>
    CEq.ssubst_congr (CEq.proof_dc hU h2) (.app_congr (.refl _) (VEq.proof_dv hU h1))
  | _, _, _, _, _, .lettens_congr h1 h2 =>
    CEq.ssubst_congr (CEq.proof_dc hU h1) (.lam_congr (CEq.proof_dc hU h2))
  | _, _, _, _, _, .lam_congr h1 => .lettens_congr (.refl _) (CEq.proof_dc hU h1)
  | _, _, _, _, _, .app_congr h1 h2 =>
    CEq.ssubst_congr (CEq.proof_dc hU h1) (.tens_congr (VEq.proof_dv hU h2) (.refl _))
  | _, _, _, _, _, .pair_congr h1 h2 => .match_congr (.refl _) (CEq.proof_dc hU h1) (CEq.proof_dc hU h2)
  | _, _, _, _, _, .fst_congr h1 => CEq.ssubst_left (CEq.proof_dc hU h1) _
  | _, _, _, _, _, .snd_congr h1 => CEq.ssubst_left (CEq.proof_dc hU h1) _
  | _, _, _, _, _, .inl_congr h1 => CEq.ssubst_left (CEq.proof_dc hU h1) _
  | _, _, _, _, _, .inr_congr h1 => CEq.ssubst_left (CEq.proof_dc hU h1) _
  | _, _, _, _, _, .match_congr h1 h2 h3 =>
    CEq.ssubst_congr (CEq.proof_dc hU h1) (.pair_congr (CEq.proof_dc hU h2) (CEq.proof_dc hU h3))
  | _, _, _, _, _, .absurd_congr h1 => CEq.ssubst_left (CEq.proof_dc hU h1) _
  | _, _, _, _, _, .opd_congr f h1 => CEq.oplAt_congr U' f _ _ (VEq.proof_dv hU h1) (.refl _)
  | _, _, _, _, _, .opl_congr f h1 h2 =>
    CEq.ssubst_congr (CEq.proof_dc hU h2)
      (.letstar_congr (.refl _) (CEq.opdAt_congr U' f _ _ (VEq.proof_dv hU h1)))
  | _, _, _, _, _, .iter_congr h1 h2 =>
    CEq.ssubst_congr (CEq.proof_dc hU h1) (CEq.fixAt_congr U' _ _ (.refl _) (CEq.proof_dc hU h2))
  | _, _, _, _, _, .fix_congr h1 h2 =>
    CEq.ssubst_congr (CEq.proof_dc hU h1) (CEq.iterAt_congr U' _ _ (.refl _) (CEq.proof_dc hU h2))
  -- ⊸-β: `((λ°z. t)[u])ᶜ ≡ uᶜ[(λ°k. tᶜ)[k]/k] = uᶜ[tᶜ/k] = (t[u/z])ᶜ`
  | _, _, _, _, _, .lolli_beta t u => by
    refine .trans ?_ (CEq.dc_ssubst U' t u).symm
    simp only [Cmp.dc_lapp, Val.dv_llam]
    exact CEq.ssubst_right _ ((CEq.lolli_beta _ _).trans (.of_eq (Cmp.ssubst_stoup _)))
  -- I-β: `(let ∗ = ∗; u)ᶜ ≡ k[uᶜ/k] ≡ uᶜ`
  | _, _, _, _, _, .one_beta u =>
    .of_eq (by simp only [Cmp.dc_letstar, Cmp.dc_star, Cmp.stoup_ssubst])
  -- I-η
  | _, _, _, _, _, .one_eta t u => by
    refine .trans ?_ (CEq.dc_ssubst U' u t).symm
    simp only [Cmp.dc_letstar]
    exact CEq.ssubst_right _ ((CEq.dc_ssubst U' u .star).trans
      (.of_eq (by simp only [Cmp.dc_star, Cmp.stoup_ssubst])))
  -- F⊗-β, by ⇒-β
  | _, _, _, _, _, .tens_beta v t u => by
    refine .trans ?_ (CEq.dc_ssubst U' (u.subst₁ v) t).symm
    simp only [Cmp.dc_lettens, Cmp.dc_tens, Cmp.ssubst_ssubst, Cmp.ssubst, Cmp.dc_subst₁]
    exact CEq.ssubst_right _ (CEq.arr_beta _ _)
  -- F⊗-η, by ⇒-η
  | _, _, _, _, _, .tens_eta t u => by
    refine .trans ?_ (CEq.dc_ssubst U' u t).symm
    simp only [Cmp.dc_lettens]
    refine CEq.ssubst_right _ ?_
    refine .trans (CEq.lam_congr (CEq.dc_ssubst U' _ _)) ?_
    simp only [Cmp.dc_tens, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst, Val.dv_var, Var.dv_z,
      Cmp.dc_wk]
    exact .arr_eta _
  -- ⇒-β, by F⊗-β
  | _, _, _, _, _, .arr_beta t v => by
    simp only [Cmp.dc_app, Cmp.dc_lam, Cmp.ssubst, Cmp.dc_subst₁]
    exact (CEq.tens_beta _ _ _).trans (.of_eq (Cmp.ssubst_stoup _))
  -- ⇒-η, by F⊗-η
  | _, _, _, _, _, .arr_eta t => by
    simp only [Cmp.dc_lam, Cmp.dc_app, Val.dv_var, Var.dv_z, Cmp.dc_wk]
    exact (CEq.tens_eta .stoup t.dc).trans (.of_eq (Cmp.ssubst_stoup _))
  -- &-β, by ⊕-β
  | _, _, _, _, _, .fst_pair t u => by
    simp only [Cmp.dc_fst, Cmp.dc_pair, Cmp.ssubst]
    exact (CEq.match_beta_l _ _ _).trans (.of_eq (Cmp.ssubst_stoup _))
  | _, _, _, _, _, .snd_pair t u => by
    simp only [Cmp.dc_snd, Cmp.dc_pair, Cmp.ssubst]
    exact (CEq.match_beta_r _ _ _).trans (.of_eq (Cmp.ssubst_stoup _))
  -- &-η, by ⊕-η
  | _, _, _, _, _, .with_eta t => by
    simp only [Cmp.dc_pair, Cmp.dc_fst, Cmp.dc_snd]
    exact (CEq.match_eta .stoup t.dc).trans (.of_eq (Cmp.ssubst_stoup _))
  -- ⊤-η, by the ∅-rule
  | _, _, _, _, _, .top_eta t => by
    simp only [Cmp.dc_top]
    exact (CEq.of_eq (Cmp.ssubst_stoup _).symm).trans (CEq.empty_eta .stoup t.dc).symm
  -- ⊕-β, by &-β
  | _, _, _, _, _, .match_beta_l t u₁ u₂ => by
    refine .trans ?_ (CEq.dc_ssubst U' u₁ t).symm
    simp only [Cmp.dc_match, Cmp.dc_inl, Cmp.ssubst_ssubst, Cmp.ssubst]
    exact CEq.ssubst_right _ (CEq.fst_pair _ _)
  | _, _, _, _, _, .match_beta_r t u₁ u₂ => by
    refine .trans ?_ (CEq.dc_ssubst U' u₂ t).symm
    simp only [Cmp.dc_match, Cmp.dc_inr, Cmp.ssubst_ssubst, Cmp.ssubst]
    exact CEq.ssubst_right _ (CEq.snd_pair _ _)
  -- ⊕-η, by &-η
  | _, _, _, _, _, .match_eta t u => by
    refine .trans ?_ (CEq.dc_ssubst U' u t).symm
    simp only [Cmp.dc_match]
    refine CEq.ssubst_right _ ?_
    refine .trans (CEq.pair_congr (CEq.dc_ssubst U' u _) (CEq.dc_ssubst U' u _)) ?_
    simp only [Cmp.dc_inl, Cmp.dc_inr, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .with_eta _
  -- the ∅-rule, by ⊤-η
  | _, _, _, _, _, .empty_eta t u => by
    refine .trans ?_ (CEq.dc_ssubst U' u t).symm
    simp only [Cmp.dc_absurd]
    exact CEq.ssubst_right _ (CEq.top_eta _).symm
  -- data and value let: each rule is translated to an instance of itself, by 7.4(a)
  | _, _, _, _, _, .pair_beta v w e => by
    simp only [Cmp.dc_letpair, Val.dv_pair, Cmp.dc_subst₂]
    exact .pair_beta _ _ _
  | _, _, _, _, _, .pair_eta v e => by
    simp only [Cmp.dc_letpair, Cmp.dc_subst_pair, Cmp.dc_subst₁]
    exact .pair_eta _ _
  | _, _, _, _, _, .case_beta_l v e e' => by
    simp only [Cmp.dc_case, Val.dv_inl, Cmp.dc_subst₁]
    exact .case_beta_l _ _ _
  | _, _, _, _, _, .case_beta_r v e e' => by
    simp only [Cmp.dc_case, Val.dv_inr, Cmp.dc_subst₁]
    exact .case_beta_r _ _ _
  | _, _, _, _, _, .case_eta v e => by
    simp only [Cmp.dc_case, Cmp.dc_substTop, Val.dv_inl, Val.dv_inr, Val.dv_var, Var.dv_z,
      Cmp.dc_subst₁]
    exact .case_eta _ _
  | _, _, _, _, _, .zero_eta v e => by
    simp only [Cmp.dc_abort, Cmp.dc_subst₁]
    exact .zero_eta _ _
  | _, _, _, _, _, .let_beta v e => by
    simp only [Cmp.dc_let, Cmp.dc_subst₁]
    exact .let_beta _ _
  -- stoup let
  | _, _, _, _, _, .slet_beta t u => by
    simp only [Cmp.dc_slet]
    exact (CEq.slet_beta _ _).trans (CEq.dc_ssubst U' u t).symm
  -- iter-β, by fix-β
  | _, _, _, _, _, .iter_beta s t => by
    simp only [Cmp.dc_iter, Cmp.dc_match, Cmp.dc_stoup, Cmp.stoup_ssubst]
    refine .trans (CEq.ssubst_right _ (CEq.fixAt_beta U' _ _ .stoup t.dc)) ?_
    refine .trans (.of_eq (Cmp.ssubst_ssubst _ _ _).symm) ?_
    exact CEq.ssubst_left (CEq.dc_ssubst U' t s).symm _
  -- iter-nat, by fix-nat
  | _, _, _, _, _, .iter_nat (S₁ := S₁) (S₂ := S₂) (S₂' := S₂') s t u => by
    refine .trans (CEq.dc_ssubst U' u (.iter s t)) ?_
    simp only [Cmp.dc_iter, Cmp.dc_match, Cmp.dc_inl, Cmp.dc_inr, Cmp.dc_stoup,
      Cmp.stoup_ssubst, Cmp.ssubst_ssubst, Cmp.fixAt_ssubst]
    refine CEq.ssubst_right _ ?_
    exact (CEq.of_eq (by rw [Cmp.ssubst_stoup])).trans
      (CEq.fixAt_nat U' S₂.dl_toC S₂'.dl_toC S₁.dl_toC .stoup u.dc t.dc)
  -- iter-codiag, by fix-diag
  | _, _, _, _, _, .iter_codiag s t => by
    simp only [Cmp.dc_iter, Cmp.dc_match, Cmp.dc_inr, Cmp.dc_stoup, Cmp.stoup_ssubst]
    exact CEq.ssubst_right _ (CEq.fixAt_diag U' _ _ _ .stoup t.dc)
  -- iter-unif, by fix-unif for `hᶜ`
  | _, _, _, _, _, .iter_unif (S₁ := S₁) (S₁' := S₁') (S₂ := S₂) s h t t' hh hp => by
    have ih := CEq.proof_dc hU hp
    simp only [Cmp.dc_iter]
    refine .trans ?_ (CEq.ssubst_left (CEq.dc_ssubst U' h s).symm _)
    refine .trans ?_ (.of_eq (Cmp.ssubst_ssubst _ _ _).symm)
    refine CEq.ssubst_right _ ?_
    refine CEq.fixAt_unif U' S₂.dl_toC S₁.dl_toC S₁'.dl_toC .stoup h.dc t.dc t'.dc
      (hU.ret h hh) ?_
    refine .trans ?_ (ih.trans (CEq.dc_ssubst U' t' h))
    simp only [Cmp.dc_match, Cmp.dc_inl, Cmp.dc_inr, Cmp.dc_stoup, Cmp.stoup_ssubst]
    exact .refl _
  -- fix-β, by iter-β and 7.2(b)
  | _, _, _, _, _, .fix_beta s t => by
    refine .trans ?_ (CEq.dc_ssubst U' t _).symm
    simp only [Cmp.dc_fix, Cmp.dc_pair, Cmp.ssubst]
    refine .trans (CEq.ssubst_right _ (CEq.iterAt_beta U' _ _ .stoup t.dc)) ?_
    refine .trans (CEq.ssubst_match _ _ _ _) ?_
    simp only [Cmp.ssubst_stoup]
    exact .refl _
  -- fix-nat, by iter-nat
  | _, _, _, _, _, .fix_nat (L := L) (L' := L') (M := M) s u t => by
    simp only [Cmp.dc_fix]
    refine .trans (CEq.ssubst_left (CEq.dc_ssubst U' u s) _) ?_
    refine .trans (.of_eq (Cmp.ssubst_ssubst _ _ _)) ?_
    refine CEq.ssubst_right _ ?_
    refine .trans (CEq.iterAt_nat U' M.dr_toC L.dr_toC L'.dr_toC .stoup t.dc u.dc) ?_
    refine CEq.iterAt_congr U' _ _ (.refl _) ?_
    refine .symm (.trans (CEq.dc_ssubst U' t _) ?_)
    simp only [Cmp.dc_pair, Cmp.dc_snd, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    refine CEq.match_congr (.refl _) ?_ (.refl _)
    refine .trans (CEq.dc_ssubst U' u _) ?_
    simp only [Cmp.dc_fst, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .refl _
  -- fix-diag, by iter-codiag
  | _, _, _, _, _, .fix_diag s t => by
    simp only [Cmp.dc_fix, Cmp.dc_stoup, Cmp.stoup_ssubst]
    refine CEq.ssubst_right _ ?_
    refine .trans (CEq.iterAt_codiag U' _ _ _ .stoup t.dc) ?_
    refine CEq.iterAt_congr U' _ _ (.refl _) ?_
    refine .symm (.trans (CEq.dc_ssubst U' t _) ?_)
    simp only [Cmp.dc_pair, Cmp.dc_snd, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .refl _
  -- fix-unif, by iter-unif for `hᶜ`
  | _, _, _, _, _, .fix_unif (L := L) (M := M) (M' := M') s h t t' hh hp => by
    have ih := CEq.proof_dc hU hp
    refine .trans ?_ (CEq.dc_ssubst U' h _).symm
    simp only [Cmp.dc_fix, Cmp.ssubst_ssubst, Cmp.iterAt_ssubst, Cmp.stoup_ssubst]
    refine CEq.ssubst_right _ ?_
    refine .trans (CEq.iterAt_unif U' M.dr_toC M'.dr_toC L.dr_toC .stoup h.dc t.dc t'.dc
      (hU.lab h hh) ?_) (.of_eq (by rw [Cmp.ssubst_stoup]))
    refine .trans ?_ (ih.trans (CEq.dc_ssubst U' h t'))
    refine .symm (.trans (CEq.dc_ssubst U' t _) ?_)
    simp only [Cmp.dc_pair, Cmp.dc_fst, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    refine CEq.match_congr (.refl _) (.refl _) ?_
    refine .trans (CEq.dc_ssubst U' h _) ?_
    simp only [Cmp.dc_snd, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .refl _
end

end EEC

end SSA
