module

public import Silmaril.SSA.HigherEEC.Equations
public import Silmaril.SSA.HigherEEC.Interpretation
import Silmaril.SSA.Krishnaswami.Cat.KForm.Thms

public section

namespace Silmaril.Proofs.SSA.HigherEEC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Silmaril.SSA.HigherEEC
open _root_.SSA (Sig Model ElgotModel Distributive)
open _root_.SSA.EEC (Interp)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V} (I : Interp S N)
  {K : Constants S} (e : Environment I K)

omit [MonoidalClosed V] in
private theorem map_one (M : Model V) {Γ A B : V} (w : Γ ⊗ A ⟶ B) :
    Model.ofK (.free M M.I A) (.free M M.I B) (M.Kd.pure w) = M.cocur (w ≫ M.inn B M.I) :=
  Model.toK_injective _ _ ((Model.toK_ofK _ _ _).trans
    ((Model.toK_cocur _ _).trans (Model.toK₀_pure w)).symm)

theorem sound {X Y} {f g : Term K X Y} (h : Eqn f g) : eval I e f = eval I e g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | value h => exact (value_iff I e _ _).mpr (Interp.sound_val_pure h)
  | compute h => exact (compute_iff I e _ _).mpr (Interp.sound_cmp_pure h)
  | comp _ _ i j | pair _ _ i j | cases _ _ i j | seq _ _ i j
  | pairC _ _ i j | casesC _ _ i j => simp only [eval, i, j]
  | lam _ i | unlam _ i | cur _ i | cocur _ i
  | mapRet _ _ _ i | iter _ _ _ i => simp only [eval, i]
  | mapLab _ _ _ i | fix _ _ _ i => simp only [eval, i]; rfl
  | id_comp => exact Category.id_comp _
  | comp_id => exact Category.comp_id _
  | assoc => exact Category.assoc _ _ _
  | comp_const => exact comp_toUnit_assoc _ _
  | unit => exact toUnit_unique _ _
  | fst => exact lift_fst _ _
  | snd => exact lift_snd _ _
  | pair_eta => simp [eval]
  | abort => exact Distributive.abort_ext _ _
  | inl | inr | cases_eta => simp [eval, _root_.SSA.lift_fst_snd_comp]
  | unlam_lam => exact Equiv.apply_symm_apply _ _
  | lam_unlam => exact Equiv.symm_apply_apply _ _
  | comp_lam => exact eval_lam_comp I e _ _
  | id_seq => exact N.id_comp _
  | seq_id => exact N.comp_id _
  | seq_assoc => exact N.assoc _ _ _
  | comp_seq => exact N.reidx_comp _ _ _
  | comp_linId | comp_fstC | comp_sndC | comp_inlC | comp_inrC => exact comp_toUnit_assoc _ _
  | comp_cur => simp only [eval, eval_extend, N.toModel.reidx_cur]
  | comp_cocur => simp only [eval, eval_extend, N.toModel.reidx_cocur]
  | cur_beta => exact N.cur_ev _
  | cur_eta => exact N.toModel.cur_eta _
  | cocur_beta => exact N.inn_cocur _
  | cocur_eta => exact N.toModel.cocur_eta _
  | fstC => exact N.pair_fst _ _
  | sndC => exact N.pair_snd _ _
  | pairC_eta => exact N.toModel.pair_eta _
  | top => exact N.top_ext _ _
  | inlC => exact N.inl_copair _ _
  | inrC => exact N.inr_copair _ _
  | casesC_eta => exact N.toModel.copair_eta _
  | empty => exact N.empty_ext _ _
  | mapRet_one w => exact map_one N.toModel (eval I e w)
  | mapLab_one w => exact map_one N.toModel.dual (eval I e w)
  | mapRet_id p =>
    exact Model.toK_injective _ _ ((mapRet_pure I e p p _).trans (Model.toK_id (p.ret I) _).symm)
  | mapLab_id p =>
    exact Model.toK_injective (M := N.toModel.dual) _ _
      ((mapLab_pure I e p p _).trans (Model.toK_id (M := N.toModel.dual) (p.lab I) _).symm)
  | iter_subst p q => exact Model.reidx_it N.itD (p.ret I) (q.ret I) _ _
  | fix_subst p q => exact Model.reidx_it (M := N.toModel.dual) N.itL (q.lab I) (p.lab I) _ _
  | iter_unfold p q => exact Model.it_fix N.itD (p.ret I) (q.ret I) _
  | fix_unfold p q => exact Model.it_fix (M := N.toModel.dual) N.itL (q.lab I) (p.lab I) _
  | iter_nat p q r => exact Model.it_nat N.itD (p.ret I) (q.ret I) (r.ret I) _ _
  | fix_nat p q r => exact Model.it_nat (M := N.toModel.dual) N.itL (q.lab I) (p.lab I) (r.lab I) _ _
  | iter_diag p q => exact Model.it_codiag N.itD (p.ret I) (q.ret I) _
  | fix_diag p q => exact Model.it_codiag (M := N.toModel.dual) N.itL (q.lab I) (p.lab I) _
  | iter_uniform p p' q w t t' _ ih =>
    exact Model.it_unif N.itD (p.ret I) (p'.ret I) (q.ret I)
      _ _ (mapRet_pure I e p p' w) _ _ ih
  | fix_uniform p q q' w t t' _ ih =>
    exact Model.it_unif (M := N.toModel.dual) N.itL (q.lab I) (q'.lab I) (p.lab I)
      _ _ (mapLab_pure I e q q' w) _ _ ih

end Silmaril.Proofs.SSA.HigherEEC
