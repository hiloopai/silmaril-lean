module

public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

theorem proof_sound {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : a ≈ a') :
    I.interp a = I.interp a' := by
  induction h with
  | refl a => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pop_congr p _ ih => simp [interp, ih]
  | eop_congr f _ ih => simp [interp, ih]
  | let_congr _ _ iha ihb => simp [interp, iha, ihb]
  | pair_congr _ _ iha ihb => simp [interp, iha, ihb]
  | letpair_congr _ _ iha ihc => simp [interp, iha, ihc]
  | inl_congr _ ih => simp [interp, ih]
  | inr_congr _ ih => simp [interp, ih]
  | case_congr _ _ _ iha ihb ihc => simp [interp, iha, ihb, ihc]
  | abort_congr _ ih => simp [interp, ih]
  | iter_congr _ _ iha ihb => simp [interp, iha, ihb]
  | let_eta a => simp [interp]
  | let_beta v b => simp [interp, interp_up, interp_subst]
  | let_assoc a b c => simp [interp, interp_ren, K.bind_assoc]
  | pop_bind p a => simp [interp]
  | eop_bind f a => simp [interp]
  | pair_bind a b => simp [interp, interp_ren]
  | inl_bind a => simp [interp]
  | inr_bind a => simp [interp]
  | letpair_bind a c => simp [interp, interp_ren]
  | case_bind a b c => simp [interp, interp_ren]
  | abort_bind a => simp [interp]
  | iter_bind a b => simp [interp, interp_ren]
  | unit_eta v =>
    simp only [interp, interp_up]
    exact congrArg _ (toUnit_unique _ _)
  | pair_beta a b c => simp [interp, interp_ren, K.bind_assoc]
  | pair_eta a => simp [interp]
  | let_pair_assoc a c d =>
    simp only [interp, interp_ren, ren_lift, ren_wk_wk, K.bind_assoc, K.reidx_bind,
      K.reidx_reidx]
    refine congrArg _ (congrArg _ (K.reidx_congr ?_ _))
    apply CartesianMonoidalCategory.hom_ext <;> simp
  | case_beta_l a b c => simp [interp, K.bind_assoc]
  | case_beta_r a b c => simp [interp, K.bind_assoc]
  | case_eta a => simp [interp, K.case_pure]
  | let_case a b c d => simp [interp, interp_ren, K.bind_assoc, K.case_bind_wk]
  | init a b b' => simp [interp, K.bind_assoc]
  | iter_beta a b =>
    simp only [interp, interp_ren, ren_lift, ren_wk_wk, var_z, K.iter_reidx_whiskerRight,
      K.pure_bind, K.reidx_reidx]
    conv_lhs => rw [K.iter_fix]
    refine congrArg _ (congrArg _ (congrArg _ (K.reidx_congr ?_ _)))
    apply CartesianMonoidalCategory.hom_ext <;> simp
  | let_iter a b c => simp [interp, interp_ren, K.bind_assoc, K.iter_bind]
  | codiag a b => simp [interp, interp_ren, K.iter_codiag, K.case_pure]
  | unif a h b b' _ ih =>
    have key := K.iter_unif (I.interpP h) (I.interp b) (I.interp b')
      (by simpa [interp, interp_ren, interp_up, interp_subst] using ih)
    simp [interp, interp_up, K.bind_assoc, key]

end Interp

end SSA
