module

public import Silmaril.SSA.Krishnaswami.Lab.Sound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc

attribute [local simp] comp_lift_assoc comp_toUnit whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

theorem proof_sound_val {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (h : VEqv v v') :
    I.interpP v = I.interpP v' := by
  induction h with
  | refl v => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pop_congr p _ ih => simp [interpP, ih]
  | let_congr _ _ ihv ihw => simp [interpP, ihv, ihw]
  | pair_congr _ _ ihv ihw => simp [interpP, ihv, ihw]
  | letpair_congr _ _ ihv ihw => simp [interpP, ihv, ihw]
  | inl_congr _ ih => simp [interpP, ih]
  | inr_congr _ ih => simp [interpP, ih]
  | case_congr _ _ _ ihv ih₁ ih₂ => simp [interpP, ihv, ih₁, ih₂]
  | abort_congr _ ih => simp [interpP, ih]
  | let_beta v e => simp [interpP, interpP_subst]
  | pair_beta v w e => simp [interpP, interpP_subst]
  | pair_eta v e => simp [interpP, interpP_subst]
  | case_beta_l v e e' => simp [interpP, interpP_subst]
  | case_beta_r v e e' => simp [interpP, interpP_subst]
  | case_eta v e => simp [interpP, interpP_subst, lift_fst_snd_comp]
  | zero_eta v e => exact Distributive.hom_ext_of_zero (I.interpP v) _ _
  | unit_eta v => exact toUnit_unique _ _

theorem proof_interpL_pure {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u : LTm S Γ L P} (h : u.Pure) :
    I.IsPureSem P (I.interpL u) := by
  induction h with
  | stoup => exact ⟨_, rfl⟩
  | fst _ ih => obtain ⟨w, hw⟩ := ih; exact ⟨_, by simp [interpL, hw]; rfl⟩
  | snd _ ih => obtain ⟨w, hw⟩ := ih; exact ⟨_, by simp [interpL, hw]; rfl⟩
  | pair _ _ iht ihs =>
    obtain ⟨w₁, h₁⟩ := iht; obtain ⟨w₂, h₂⟩ := ihs
    exact ⟨_, by simp [interpL, h₁, h₂, K.case_pure]; rfl⟩
  | top => exact ⟨_, K.abort_eq_pure⟩
  | lam _ ih => exact ih
  | app v _ ih => obtain ⟨w, hw⟩ := ih; exact ⟨_, by simp [interpL, hw]; rfl⟩
  | let_ v _ ih => obtain ⟨w, hw⟩ := ih; exact ⟨_, by simp [interpL, hw]; rfl⟩
  | letpair v _ ih => obtain ⟨w, hw⟩ := ih; exact ⟨_, by simp [interpL, hw]; rfl⟩
  | case v _ _ ih₁ ih₂ =>
    obtain ⟨w₁, h₁⟩ := ih₁; obtain ⟨w₂, h₂⟩ := ih₂
    exact ⟨_, by simp [interpL, h₁, h₂, K.case_pure]; rfl⟩
  | abort v => exact ⟨_, by simp [interpL, K.abort_eq_pure]; rfl⟩
  | @slet Γ L M P t u _ _ iht ihu =>
    obtain ⟨w₁, h₁⟩ := iht
    cases P with
    | lab M => obtain ⟨w₂, h₂⟩ := ihu; exact ⟨_, by simp [interpL, sbind, h₁, h₂]; rfl⟩
    | reg => obtain ⟨w₂, h₂⟩ := ihu; exact ⟨_, by simp [interpL, sbind, h₁, h₂]; rfl⟩

theorem proof_sound_lab {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LEqv u u') :
    I.interpL u = I.interpL u' := by
  induction h with
  | refl u => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fst_congr _ ih => simp [interpL, ih]
  | snd_congr _ ih => simp [interpL, ih]
  | pair_congr _ _ iht ihs => simp [interpL, iht, ihs]
  | lam_congr _ ih => simp [interpL, ih]
  | fix_congr _ _ ihs iht => simp [interpL, ihs, iht]
  | app_congr _ hv ih => simp [interpL, ih, I.proof_sound_val hv]
  | let_congr hv _ ih => simp [interpL, ih, I.proof_sound_val hv]
  | op_congr f hv _ ih => simp [interpL, ih, I.proof_sound_val hv]
  | letpair_congr hv _ ih => simp [interpL, ih, I.proof_sound_val hv]
  | case_congr hv _ _ ih₁ ih₂ => simp [interpL, ih₁, ih₂, I.proof_sound_val hv]
  | abort_congr hv => simp [interpL, I.proof_sound_val hv]
  | slet_congr _ _ iht ihu => simp [interpL, iht, ihu]
  | arr_beta r v => simp [interpL, interpL_subst, lreidx]
  | arr_eta t => simp [interpL, interpL_ren, lreidx, interpP]
  | fst_pair t s => simp [interpL]
  | snd_pair t s => simp [interpL]
  | pair_eta t => simp [interpL]
  | top_eta t => exact K.abort_ext _ _
  | letpair_beta v w r => simp [interpL, interpL_subst, lreidx, interpP]
  | letpair_eta v r => simp [interpL, interpL_subst, lreidx]
  | case_beta_l v r₁ r₂ => simp [interpL, interpL_subst, lreidx, interpP]
  | case_beta_r v r₁ r₂ => simp [interpL, interpL_subst, lreidx, interpP]
  | case_eta v r => simp [interpL, interpL_subst, lreidx, interpP, lift_fst_snd_comp]
  | zero_eta v r => exact K.hom_ext_of_zero (I.interpP v) _ _
  | let_beta v r => simp [interpL, interpL_subst, lreidx]
  | slet_beta t u => simp [interpL, interpL_ssubst]
  | fix_beta s t =>
    simp only [interpL, interpL_ssubst, sbind]
    conv_lhs => rw [K.iter_fix, K.bind_assoc, K.case_bind_wk]
    simp [-IndexedFreyd.case_reidx_whiskerRight, K.reidx_case, K.reidx_bind,
      lift_fst_comp_snd]
  | fix_nat s u t =>
    simp [interpL, interpL_ssubst, sbind, -IndexedFreyd.case_reidx_whiskerRight,
      K.reidx_case, K.reidx_bind, ← K.iter_bind, K.bind_assoc]
  | fix_diag s t =>
    simp [interpL, interpL_ssubst, sbind, K.case_pure, K.iter_codiag,
      -Distributive.case_whiskerRight_comp, Distributive.whiskerRight_case]
  | fix_unif s h t t' hp _ ih =>
    obtain ⟨w, hw⟩ := I.proof_interpL_pure hp
    have key := K.iter_unif w (I.interpL t) (I.interpL t')
      (by simpa [interpL, interpL_ssubst, sbind, hw, -IndexedFreyd.case_reidx_whiskerRight,
        K.reidx_case] using ih)
    simp [interpL, interpL_ssubst, sbind, hw, key, K.reidx_bind]

end Interp

end SSA
