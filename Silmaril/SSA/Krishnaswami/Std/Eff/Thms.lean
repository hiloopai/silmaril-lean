module

public import Silmaril.SSA.Krishnaswami.Std.Eff.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.Eff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Eff.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! Laws of the conjunction of predicates, for the laws of the order of `eff`. -/

theorem _root_.SSA.Fx.le_both {ε ε' δ : Fx} (h : ε.le δ) (h' : ε'.le δ) : (ε.both ε').le δ :=
  ⟨fun e => ⟨h.1 e, h'.1 e⟩, fun e => ⟨h.2.1 e, h'.2.1 e⟩, fun e => ⟨h.2.2 e, h'.2.2 e⟩⟩

theorem _root_.SSA.Fx.both_mono {ε₁ ε₁' ε₂ ε₂' : Fx} (h : ε₁.le ε₁') (h' : ε₂.le ε₂') :
    (ε₁.both ε₂).le (ε₁'.both ε₂') :=
  ⟨fun e => ⟨h.1 e.1, h'.1 e.2⟩, fun e => ⟨h.2.1 e.1, h'.2.1 e.2⟩,
    fun e => ⟨h.2.2 e.1, h'.2.2 e.2⟩⟩

theorem _root_.SSA.Fx.both_assoc_le (a b c : Fx) : (a.both (b.both c)).le ((a.both b).both c) :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem _root_.SSA.Fx.both_assoc_le' (a b c : Fx) : ((a.both b).both c).le (a.both (b.both c)) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem _root_.SSA.Fx.both_comm_le (a b : Fx) : (a.both b).le (b.both a) :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem _root_.SSA.Fx.both_distrib_right (a b c : Fx) :
    ((a.both b).both c).le ((a.both c).both (b.both c)) :=
  ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩

theorem _root_.SSA.Fx.both_distrib_left (c a b : Fx) :
    (c.both (a.both b)).le ((c.both a).both (c.both b)) :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩,
    fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

variable (𝔸) in
/-- The effect algebra of the standard model: an effect is its three predicates. -/
def eff : Ref.CEffAlg (thr 𝔸) where
  E _ := Fx
  one := Fx.one
  seq := Fx.both
  join := Fx.both
  star ε := ε
  par := Fx.both
  act f _ := actFx f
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
  ro_act f _ h := by exact proof_actFx_ro f h
  det_act f _ h := by exact proof_actFx_det f h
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
  actAny f := actFx f
  joinAny := Fx.none
  detachAny := Fx.nbOnly
  acquireAny := Fx.none
  acquire1Any := Fx.none
  releaseAny := Fx.nbOnly
  destroyAny := Fx.nbOnly
  act_le_any _ f _ := Fx.le_refl (actFx f)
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

/-- The meaning of an effect of the algebra is the effect. -/
theorem eff_fx {Γ : Ctx sig} (ε : (eff 𝔸).E Γ) : (eff 𝔸).fx ε = ε := rfl

end Std

end SSA
