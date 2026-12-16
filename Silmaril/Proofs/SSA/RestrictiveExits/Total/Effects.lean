module

public import Silmaril.SSA.RestrictiveExits.Total.Defs
public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Machine
public import Silmaril.Proofs.SSA.RestrictiveExits.Effects

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Total.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg Witness

/-- Reuse the existing action table and fields independent of the new state and thread model. -/
def effects (T : ThrModel model) : CEffAlg T :=
  { Witness.Proofs.effects Witness.outer with
    joinT _ := Fx.none
    detach _ := Fx.nbOnly
    acquire _ := Fx.none
    acquire1 _ := Fx.none
    release _ := Fx.nbOnly
    destroy _ := Fx.nbOnly
    le _ ε ε' := ε.le ε'
    pred_le _ _ _ _ h h' := h.has h'
    ro_act f _ h := by cases f <;> first | exact read_only | exact h.elim
    det_act f _ h := by cases f <;> first | exact read_det | exact h.elim
    not_joinT π _ := Fx.not_has_none π
    pred_detach _ _ h := h
    not_acquire π _ := Fx.not_has_none π
    not_acquire1 π _ := Fx.not_has_none π
    pred_release _ _ h := h
    pred_destroy _ _ h := h
    le_refl _ ε := Fx.le_refl ε
    le_trans h h' := h.trans h'
    subst_joinT _ _ := rfl
    subst_detach _ _ := rfl
    subst_acquire _ _ := rfl
    subst_acquire1 _ _ := rfl
    subst_release _ _ := rfl
    subst_destroy _ _ := rfl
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
    le_frame := @fun _ _ _ _ _ h => h
    le_conseq h _ := h
    par_assoc _ ε ε' ε'' := Fx.both_assoc_le ε ε' ε''
    par_assoc' _ ε ε' ε'' := Fx.both_assoc_le' ε ε' ε''
    par_comm _ ε ε' := Fx.both_comm_le ε ε'
    par_mono h h' := Fx.both_mono h h'
    seq_le_par _ ε ε' := Fx.le_refl (ε.both ε')
    acquire1_le _ _ := Fx.le_none _
    par_seq _ εc ε δ := Fx.both_assoc_le εc ε δ
    nb_detach _ := trivial
    nb_release _ := trivial
    nb_destroy _ := trivial
    act_le_any _ _ _ := Fx.le_refl _
    joinT_le_any _ _ := Fx.le_refl _
    detach_le_any _ _ := Fx.le_refl _
    acquire_le_any _ _ := Fx.le_refl _
    acquire1_le_any _ _ := Fx.le_refl _
    release_le_any _ _ := Fx.le_refl _
    destroy_le_any _ _ := Fx.le_refl _
  }

end Silmaril.SSA.RestrictiveExits.Total.Proofs
