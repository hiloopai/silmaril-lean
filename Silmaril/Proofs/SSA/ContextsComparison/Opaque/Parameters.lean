module

public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Model
public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Syntax

/-!
# Typing parameters for the countermodel

Adapt the order proofs in Neel Krishnaswami's `SSA.Std.eff` to the
new assertion type. The only enabled base instruction is scheduler
choice. Give every base instruction the conservative grade `nbOnly`.
-/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

def effects : CEffAlg threads :=
  { Std.eff ℤ with
    le := fun _ ε ε' => Fx.le ε ε'
    act := fun _ _ => Fx.nbOnly
    actAny := fun _ => Fx.nbOnly
    act_le_any := fun _ _ _ => Fx.le_refl _
    subst_act := fun _ _ _ => rfl
    subst_actAny := fun _ _ => rfl
    nb_act := fun _ _ => trivial
    ro_act := fun _ _ h => h.elim
    det_act := fun _ _ h => h.elim
    pred_le _ _ _ _ h h' := h.has h'
    le_refl _ ε := Fx.le_refl ε
    le_trans h h' := h.trans h'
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
    joinT_le_any _ _ := Fx.le_refl _
    detach_le_any _ _ := Fx.le_refl _
    acquire_le_any _ _ := Fx.le_refl _
    acquire1_le_any _ _ := Fx.le_refl _
    release_le_any _ _ := Fx.le_refl _
    destroy_le_any _ _ := Fx.le_refl _ }

theorem specs_valid (f : Std.sig.EOp) : (specs.sp f).Valid (specs.fresh f) := by
  rintro a b h ⟨rfl, rfl⟩ g w j
  cases a
  refine ⟨_, I.sched.step_eq w, Set.nonempty_iff_ne_empty.mp ⟨_, .inl rfl⟩, ?_⟩
  rintro _ (rfl | rfl)
  all_goals
    refine ⟨∅, _, emp, w, rfl, Finset.disjoint_empty_left _, j, rfl, ?_, False.elim⟩
    exact supp_subset fun π _ => rfl

theorem covered : ContextHoles.Covers label (input args) id (.reg done loop (input [])) := by
  let R : CRule → Prop := fun r => r = .stoup
  let Ax : CAx threads := noLaws
  have h : CCtxDer specs effects Ax R label (input args) (.reg done loop (input [])) :=
    typed_on specs effects Ax (R := R) rfl
  exact ContextHoles.covers equivariant noInvent w1 local_actions specs_valid
    (fun _ d => (CDerOn.valid_std equivariant noInvent w1 w2 local_actions specs_valid
      (by intro e; cases e) (by intro e; cases e) d).1) h

end SSA.ContextsComparison.Opaque.Proofs
