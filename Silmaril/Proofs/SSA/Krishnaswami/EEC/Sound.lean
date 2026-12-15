module

public import Silmaril.SSA.Krishnaswami.EEC.Sound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc


namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

variable {I} {U : Side S}

mutual
theorem proof_sound_val (hU : I.Validates U) : {Γ : Ctx S} → {A : VTy S.Base} → {v v' : Val S Γ A} →
    VEq U v v' → I.interpV v = I.interpV v'
  | _, _, _, _, .refl _ => rfl
  | _, _, _, _, .symm h => (proof_sound_val hU h).symm
  | _, _, _, _, .trans h₁ h₂ => (proof_sound_val hU h₁).trans (proof_sound_val hU h₂)
  | _, _, _, _, .pair_congr h₁ h₂ => by simp [interpV, proof_sound_val hU h₁, proof_sound_val hU h₂]
  | _, _, _, _, .pop_congr p h => by simp [interpV, proof_sound_val hU h]
  | _, _, _, _, .inl_congr h => by simp [interpV, proof_sound_val hU h]
  | _, _, _, _, .inr_congr h => by simp [interpV, proof_sound_val hU h]
  | _, _, _, _, .llam_congr h => by simp [interpV, proof_sound_cmp hU h]
  | _, _, _, _, .let_congr h₁ h₂ => by simp [interpV, proof_sound_val hU h₁, proof_sound_val hU h₂]
  | _, _, _, _, .letpair_congr h₁ h₂ => by simp [interpV, proof_sound_val hU h₁, proof_sound_val hU h₂]
  | _, _, _, _, .case_congr h h₁ h₂ => by
    simp [interpV, proof_sound_val hU h, proof_sound_val hU h₁, proof_sound_val hU h₂]
  | _, _, _, _, .abort_congr h => by simp [interpV, proof_sound_val hU h]
  | _, _, _, _, .lolli_eta v => by simp [interpV, interpC, M.id_comp]
  | _, _, _, _, .pair_beta v w e => by simp [interpV, interpV_subst]
  | _, _, _, _, .pair_eta v e => by simp [interpV, interpV_subst]
  | _, _, _, _, .case_beta_l v e e' => by simp [interpV, interpV_subst]
  | _, _, _, _, .case_beta_r v e e' => by simp [interpV, interpV_subst]
  | _, _, _, _, .case_eta v e => by simp [interpV, interpV_subst, lift_fst_snd_comp]
  | _, _, _, _, .zero_eta v e => Distributive.hom_ext_of_zero (I.interpV v) _ _
  | _, _, _, _, .unit_eta v => toUnit_unique _ _
  | _, _, _, _, .let_beta v e => by simp [interpV, interpV_subst]
theorem proof_sound_cmp (hU : I.Validates U) : {Γ : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} →
    {t t' : Cmp S Γ Δ P} → CEq U t t' → I.interpC t = I.interpC t'
  | _, _, _, _, _, .refl _ => rfl
  | _, _, _, _, _, .symm h => (proof_sound_cmp hU h).symm
  | _, _, _, _, _, .trans h₁ h₂ => (proof_sound_cmp hU h₁).trans (proof_sound_cmp hU h₂)
  | _, _, _, _, _, .let_congr h₁ h₂ => by simp [interpC, proof_sound_val hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .letpair_congr h₁ h₂ => by simp [interpC, proof_sound_val hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .case_congr h h₁ h₂ => by
    simp [interpC, proof_sound_val hU h, proof_sound_cmp hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .abort_congr h => by simp [interpC, proof_sound_val hU h]
  | _, _, _, _, _, .lapp_congr h₁ h₂ => by simp [interpC, proof_sound_val hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .slet_congr h₁ h₂ => by simp [interpC, proof_sound_cmp hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .letstar_congr h₁ h₂ => by simp [interpC, proof_sound_cmp hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .tens_congr h₁ h₂ => by simp [interpC, proof_sound_val hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .lettens_congr h₁ h₂ => by simp [interpC, proof_sound_cmp hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .lam_congr h => by simp [interpC, proof_sound_cmp hU h]
  | _, _, _, _, _, .app_congr h₁ h₂ => by simp [interpC, proof_sound_cmp hU h₁, proof_sound_val hU h₂]
  | _, _, _, _, _, .pair_congr h₁ h₂ => by simp [interpC, proof_sound_cmp hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .fst_congr h => by simp [interpC, proof_sound_cmp hU h]
  | _, _, _, _, _, .snd_congr h => by simp [interpC, proof_sound_cmp hU h]
  | _, _, _, _, _, .inl_congr h => by simp [interpC, proof_sound_cmp hU h]
  | _, _, _, _, _, .inr_congr h => by simp [interpC, proof_sound_cmp hU h]
  | _, _, _, _, _, .match_congr h h₁ h₂ => by
    simp [interpC, proof_sound_cmp hU h, proof_sound_cmp hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .absurd_congr h => by simp [interpC, proof_sound_cmp hU h]
  | _, _, _, _, _, .opd_congr f h => by simp [interpC, proof_sound_val hU h]
  | _, _, _, _, _, .opl_congr f h₁ h₂ => by simp [interpC, proof_sound_val hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .iter_congr h₁ h₂ => by simp [interpC, proof_sound_cmp hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .fix_congr h₁ h₂ => by simp [interpC, proof_sound_cmp hU h₁, proof_sound_cmp hU h₂]
  | _, _, _, _, _, .lolli_beta t u => by simp [interpC, interpV, interpC_ssubst]
  | _, _, _, _, _, .one_beta u => by simp [interpC, M.id_comp]
  | _, _, _, _, _, .one_eta t u => by simp [interpC, interpC_ssubst, M.id_comp]
  | _, _, _, _, _, .tens_beta v t u => by
    simp [interpC, interpC_ssubst, interpC_subst, M.assoc, M.inn_cocur']
  | _, _, _, _, _, .tens_eta t u => by
    simp [interpC, interpV, interpC_ssubst, interpC_ren, M.id_comp, M.cocur_eta]
  | _, _, _, _, _, .arr_beta t v => by simp [interpC, interpC_subst, M.cur_ev']
  | _, _, _, _, _, .arr_eta t => by simp [interpC, interpV, interpC_ren, M.cur_eta]
  | _, _, _, _, _, .fst_pair t u => by simp [interpC, M.pair_fst]
  | _, _, _, _, _, .snd_pair t u => by simp [interpC, M.pair_snd]
  | _, _, _, _, _, .with_eta t => by simp [interpC, M.pair_eta]
  | _, _, _, _, _, .top_eta t => M.top_ext _ _
  | _, _, _, _, _, .match_beta_l t u₁ u₂ => by
    simp [interpC, interpC_ssubst, M.assoc, M.inl_copair]
  | _, _, _, _, _, .match_beta_r t u₁ u₂ => by
    simp [interpC, interpC_ssubst, M.assoc, M.inr_copair]
  | _, _, _, _, _, .match_eta t u => by
    simp [interpC, interpC_ssubst, M.id_comp, M.copair_eta]
  | _, _, _, _, _, .empty_eta t u => by
    simp only [interpC, interpC_ssubst]
    exact congrArg _ (M.empty_ext _ _)
  | _, _, _, _, _, .pair_beta v w e => by simp [interpC, interpV, interpC_subst]
  | _, _, _, _, _, .pair_eta v e => by simp [interpC, interpC_subst]
  | _, _, _, _, _, .case_beta_l v e e' => by simp [interpC, interpV, interpC_subst]
  | _, _, _, _, _, .case_beta_r v e e' => by simp [interpC, interpV, interpC_subst]
  | _, _, _, _, _, .case_eta v e => by
    simp [interpC, interpV, interpC_subst, lift_fst_snd_comp]
  | _, _, _, _, _, .zero_eta v e => Distributive.hom_ext_of_zero (I.interpV v) _ _
  | _, _, _, _, _, .let_beta v e => by simp [interpC, interpC_subst]
  | _, _, _, _, _, .slet_beta t u => by simp [interpC, interpC_ssubst]
  | _, _, _, _, _, .iter_beta s t => by
    simp only [interpC, interpC_ssubst, M.assoc, M.id_comp]
    exact congrArg _ (I.it_fix _ _ _)
  | _, _, _, _, _, .iter_nat s t u => by
    simp only [interpC, interpC_ssubst, M.assoc, M.id_comp]
    exact congrArg _ (I.it_nat _ _ _ _ _)
  | _, _, _, _, _, .iter_codiag s t => by
    simp only [interpC, M.id_comp]
    exact congrArg _ (I.it_codiag _ _ _)
  | _, _, _, _, _, .iter_unif s h t t' hh hyp => by
    obtain ⟨w, hw⟩ := hU.ret h hh
    have key := proof_sound_cmp hU hyp
    simp only [interpC, interpC_ssubst, M.id_comp] at key
    simp only [interpC, interpC_ssubst, M.assoc]
    exact congrArg _ (I.it_unif _ _ _ _ w hw _ _ key)
  | _, _, _, _, _, .fix_beta s t => by
    simp only [interpC, interpC_ssubst]
    conv_lhs => rw [I.fx_fix]
    rw [← M.assoc, M.comp_pair, M.comp_id]
  | _, _, _, _, _, .fix_nat s u t => by
    simp only [interpC, interpC_ssubst, M.assoc, M.id_comp]
    exact congrArg _ (I.fx_nat _ _ _ _ _)
  | _, _, _, _, _, .fix_diag s t => by
    simp only [interpC, interpC_ssubst, M.id_comp]
    exact congrArg _ (I.fx_diag _ _ _)
  | _, _, _, _, _, .fix_unif s h t t' hh hyp => by
    obtain ⟨w, hw⟩ := hU.lab h hh
    have key := proof_sound_cmp hU hyp
    simp only [interpC, interpC_ssubst, M.id_comp] at key
    simp only [interpC, interpC_ssubst, M.assoc]
    exact congrArg _ (I.fx_unif _ _ _ _ w hw _ _ key)
end

end Interp

end EEC

end SSA
