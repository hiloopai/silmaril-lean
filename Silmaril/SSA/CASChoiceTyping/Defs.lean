module

public import Silmaril.SSA.CASChoice.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageEff.Thms

/-! Resource typing of the §6 programs of Neel Krishnaswami's *ssa-v2*.
Only the pure operations vary between the two signatures. -/

@[expose] public section
namespace SSA.CASChoiceTyping

open CASChoice Designated.Ref Designated.RAV.Atomic RAV.Atomic
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

/-- Retain every field of the atomic-stage specification at the new pure signature. -/
def specs : Specified.Ref.OpSpecs P.threads where
  fresh := (aSpecs (iThr A) Counting.iapp Counting.iapp_smul).fresh
  sp f := { (aSpecs (iThr A) Counting.iapp Counting.iapp_smul).sp f with }

/-- Reindex Krishnaswami’s `aEff` (lean/SSA/RA/Atomic/StageEff.lean).
The fields mentioning source syntax use the same arguments over `P.sig`. -/
def effects : CEffAlg P.threads :=
  { aEff (iThr A) with
    act _ _ := Fx.nbOnly
    joinT _ := Fx.none
    detach _ := Fx.nbOnly
    acquire _ := Fx.none
    acquire1 _ := Fx.none
    release _ := Fx.nbOnly
    destroy _ := Fx.nbOnly
    le _ ε ε' := ε.le ε'
    pred_le _ _ _ _ h h' := h.has h'
    not_joinT π _ := Fx.not_has_none π
    pred_detach _ _ h := h
    pred_newlock _ h := h
    not_acquire π _ := Fx.not_has_none π
    not_acquire1 π _ := Fx.not_has_none π
    pred_release _ _ h := h
    pred_destroy _ _ h := h
    le_refl _ ε := Fx.le_refl ε
    le_trans h h' := Fx.le.trans h h'
    subst _ ε := ε
    subst_id _ := rfl
    subst_subst _ _ _ := rfl
    subst_one _ := rfl
    subst_seq _ _ _ := rfl
    subst_join _ _ _ := rfl
    subst_star _ _ := rfl
    subst_par _ _ _ := rfl
    subst_act _ _ _ := rfl
    subst_observe _ := rfl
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
    joinT_congr _ _ _ _ := Fx.le_refl _
    detach_congr _ _ _ _ := Fx.le_refl _
    acquire_congr _ _ _ _ := Fx.le_refl _
    acquire1_congr _ _ _ _ := Fx.le_refl _
    release_congr _ _ _ _ := Fx.le_refl _
    destroy_congr _ _ _ _ := Fx.le_refl _
    pred_subst _ _ _ := Iff.rfl
    nb_act _ _ := trivial
    le_env h _ := h
    wk_bound _ ε := ⟨ε, Fx.le_refl _, fun _ => Iff.rfl⟩
    par_assoc _ ε ε' ε'' := Fx.both_assoc_le ε ε' ε''
    par_assoc' _ ε ε' ε'' := Fx.both_assoc_le' ε ε' ε''
    par_comm _ ε ε' := Fx.both_comm_le ε ε'
    par_mono h h' := Fx.both_mono h h'
    seq_le_par _ ε ε' := Fx.le_refl (ε.both ε')
    acquire1_le _ _ := Fx.le_refl _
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
    subst_actAny _ _ := rfl
    subst_joinAny _ := rfl
    subst_detachAny _ := rfl
    subst_acquireAny _ := rfl
    subst_acquire1Any _ := rfl
    subst_releaseAny _ := rfl
    subst_destroyAny _ := rfl }

/-- The common closed region judgment. No predicate is required of the resulting
effect, and the stoup may itself have any effect. -/
abbrev Typed {τ : P.sig.Ty} (Ax : CAx P.threads) (F : CAssn P.threads [])
    (φ : Fx) (r : CTm P.threads [] .nil (.arr τ) .reg) :=
  RunOrder.Ref.CDerOn (specs P) (effects P) Ax (fun _ => Ref.CRuleD16.NoRoInv)
    (.reg .part (.arr τ F.wk φ) r F Fx.none)

end
end SSA.CASChoiceTyping
