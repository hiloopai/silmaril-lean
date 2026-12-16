module

public import Silmaril.SSA.RestrictiveExits.Witness
public import Silmaril.Proofs.SSA.RestrictiveExits.Machine

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Witness.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg

-- The proof fields use Krishnaswami's three-predicate algebra from Std.Eff,
-- as in the scheduler specialization in Conservativity.Choice.
def grade : Action → Fx
  | .read => Fx.one
  | .schedule => Fx.nbOnly

def effects (T : ThrModel model) : CEffAlg T where
  E _ := Fx
  one := Fx.one
  seq := Fx.both
  join := Fx.both
  star ε := ε
  par := Fx.both
  act f _ := grade f
  inhale := Fx.none
  exhale := Fx.detNb
  observe := Fx.one
  new := Fx.detNb
  fork := Fx.nbOnly
  joinT _ := Fx.none
  detach _ := Fx.nbOnly
  newlock := Fx.nbOnly
  acquire _ := Fx.none
  acquire1 _ := Fx.none
  release _ := Fx.nbOnly
  destroy _ := Fx.nbOnly
  wk ε := ε
  le _ ε ε' := ε.le ε'
  pred π ε := ε.has π
  pred_seq _ _ _ h := Fx.has_both.1 h
  pred_join _ _ _ h := Fx.has_both.1 h
  pred_star _ _ h := h
  pred_par _ _ _ h := Fx.has_both.1 h
  pred_wk _ _ h := h
  pred_le _ _ _ _ h h' := h.has h'
  ro_act f _ h := by cases f <;> first | exact read_only | exact h.elim
  det_act f _ h := by cases f <;> first | exact read_det | exact h.elim
  not_inhale π := Fx.not_has_none π
  not_ro_exhale := id
  not_ro_new := id
  pred_fork _ h := h
  not_joinT π _ := Fx.not_has_none π
  pred_detach _ _ h := h
  pred_newlock _ h := h
  not_acquire π _ := Fx.not_has_none π
  not_acquire1 π _ := Fx.not_has_none π
  pred_release _ _ h := h
  pred_destroy _ _ h := h
  le_refl _ ε := Fx.le_refl ε
  le_trans h h' := h.trans h'
  subst _ ε := ε
  subst_id _ := rfl
  subst_subst _ _ _ := rfl
  subst_one _ := rfl
  subst_seq _ _ _ := rfl
  subst_join _ _ _ := rfl
  subst_star _ _ := rfl
  subst_par _ _ _ := rfl
  subst_act _ _ _ := rfl
  subst_inhale _ := rfl
  subst_exhale _ := rfl
  subst_observe _ := rfl
  subst_new _ := rfl
  subst_fork _ := rfl
  subst_joinT _ _ := rfl
  subst_detach _ _ := rfl
  subst_newlock _ := rfl
  subst_acquire _ _ := rfl
  subst_acquire1 _ _ := rfl
  subst_release _ _ := rfl
  subst_destroy _ _ := rfl
  wk_eq _ := rfl
  le_subst := @fun _ _ _ _ _ _ h => h
  seq_assoc _ ε ε' ε'' := Fx.both_assoc_le ε ε' ε''
  seq_assoc' _ ε ε' ε'' := Fx.both_assoc_le' ε ε' ε''
  one_seq _ ε := Fx.le_both (Fx.one_le ε) (Fx.le_refl ε)
  one_seq' _ ε := Fx.both_le_right Fx.one ε
  seq_one _ ε := Fx.le_both (Fx.le_refl ε) (Fx.one_le ε)
  seq_one' _ ε := Fx.both_le_left ε Fx.one
  seq_mono h h' := Fx.both_mono h h'
  le_join_left _ ε ε' := Fx.both_le_left ε ε'
  le_join_right _ ε ε' := Fx.both_le_right ε ε'
  join_le h h' := Fx.le_both h h'
  join_seq _ ε ε' δ := Fx.both_distrib_right ε ε' δ
  seq_join _ δ ε ε' := Fx.both_distrib_left δ ε ε'
  one_le _ ε := Fx.one_le ε
  star_unfold _ ε := Fx.le_both (Fx.one_le ε) (Fx.le_both (Fx.le_refl ε) (Fx.le_refl ε))
  act_congr _ _ _ _ _ := Fx.le_refl _
  pred_one π := Fx.has_one π
  pred_seq_mk _ _ _ h h' := Fx.has_both.2 ⟨h, h'⟩
  pred_join_mk _ _ _ h h' := Fx.has_both.2 ⟨h, h'⟩
  pred_star_mk _ _ h := h
  pred_subst _ _ _ := Iff.rfl
  ro_observe := trivial
  det_exhale := trivial
  det_observe := trivial
  det_new := trivial
  nb_act f _ := by cases f <;> trivial
  nb_exhale := trivial
  nb_observe := trivial
  nb_new := trivial
  le_frame := @fun _ _ _ _ _ h => h
  le_conseq h _ := h
  par_assoc _ ε ε' ε'' := Fx.both_assoc_le ε ε' ε''
  par_assoc' _ ε ε' ε'' := Fx.both_assoc_le' ε ε' ε''
  par_comm _ ε ε' := Fx.both_comm_le ε ε'
  par_mono h h' := Fx.both_mono h h'
  seq_le_par _ ε ε' := Fx.le_refl (ε.both ε')
  acquire1_le _ _ := Fx.le_none _
  par_seq _ εc ε δ := Fx.both_assoc_le εc ε δ
  pred_par_mk _ _ _ h h' := Fx.has_both.2 ⟨h, h'⟩
  nb_fork := trivial
  nb_detach _ := trivial
  nb_newlock := trivial
  nb_release _ := trivial
  nb_destroy _ := trivial
  actAny f := grade f
  joinAny := Fx.none
  detachAny := Fx.nbOnly
  acquireAny := Fx.none
  acquire1Any := Fx.none
  releaseAny := Fx.nbOnly
  destroyAny := Fx.nbOnly
  act_le_any _ _ _ := Fx.le_refl _
  joinT_le_any _ _ := Fx.le_refl _
  detach_le_any _ _ := Fx.le_refl _
  acquire_le_any _ _ := Fx.le_refl _
  acquire1_le_any _ _ := Fx.le_refl _
  release_le_any _ _ := Fx.le_refl _
  destroy_le_any _ _ := Fx.le_refl _
  subst_actAny _ _ := rfl
  subst_joinAny _ := rfl
  subst_detachAny _ := rfl
  subst_acquireAny _ := rfl
  subst_acquire1Any _ := rfl
  subst_releaseAny _ := rfl
  subst_destroyAny _ := rfl


end Silmaril.SSA.RestrictiveExits.Witness.Proofs
