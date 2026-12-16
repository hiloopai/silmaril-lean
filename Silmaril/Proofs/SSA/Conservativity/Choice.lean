module

public import Silmaril.SSA.Conservativity.Choice
import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms
import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg Choice
open scoped ProdAlg

theorem choice_valid (f : sig.EOp) : (specs.sp f).Valid (specs.fresh f) :=
  Std.chSpec_valid

theorem choice_free : FreePre specs := fun _ _ => ⟨.unit, fun _ => rfl⟩

-- Specialization of Neel Krishnaswami's Std.eff to the scheduler signature.
-- Reuse its order on predicates and its proofs of the algebraic laws.
def effects {W : Type} [NomSepAlg ℕ W] {I : Model ℕ sig W} (T : ThrModel I) : CEffAlg T where
  E _ := Fx
  one := Fx.one
  seq := Fx.both
  join := Fx.both
  star ε := ε
  par := Fx.both
  act _ _ := Fx.nbOnly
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
  ro_act _ _ h := h.elim
  det_act _ _ h := h.elim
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
  nb_act _ _ := trivial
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
  actAny _ := Fx.nbOnly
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

theorem choice_effects : Nonempty (CEffAlg threads) := ⟨effects threads⟩

theorem jumps {W : Type} [NomSepAlg ℕ W] {I : Model ℕ sig W} {T : ThrModel I}
    (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T)
    (hv : ∀ γ : I.env [], I.val (.pop () .unit) γ = I.val (.inl .unit : Tm sig .pure [] (.sum .unit .unit)) γ) :
    CDerOn Sg E Ax jumpRules ((plainEq T computed literal).judg false) := by
  let A : sig.Ty := .sum .unit .unit
  let L := plain T [] (.arr A)
  have jump (v : Tm sig .pure [] A) :
      CDerOn Sg E Ax jumpRules (.reg .part L (.app .stoup v) .top E.inhale) :=
    .app (Or.inr (Or.inl rfl)) _ (.stoup (Or.inl rfl) _) v
      ⟨E.not_inhale .ro, E.not_inhale .det, E.not_inhale .nb⟩
  let c : CTm T [A] (.arr A) .reg := .app .stoup (.var .z)
  have slot (v : Tm sig .pure [] A) : c.subst₁ v = .app .stoup v := by
    simp only [c, CTm.subst, Tm.subst, Tm.up_pure]; rfl
  change CDerOn Sg E Ax jumpRules
    (.eqReg false L (.app .stoup (.pop () .unit)) (.app .stoup (.inl .unit)) .top)
  rw [← slot (.pop () .unit), ← slot (.inl .unit)]
  refine .rewrite (ε := E.inhale) (ε' := E.inhale) (Or.inr (Or.inr rfl)) c
    (fun γ _ => hv γ) ?_ ?_
  all_goals rw [slot]; exact jump _

theorem choice_equal (E : CEffAlg threads) :
    CDerOn specs E noAx jumpRules ((plainEq threads computed literal).judg false) :=
  jumps specs E noAx (by intro γ; simp [Model.val, model])

open CategoryTheory in
private def other : Interp sig TypeModel.rel.{0} where
  base _ := PUnit
  pop _ := ↾fun _ => Sum.inr PUnit.unit
  eop _ := fun _ => ∅

theorem choice_separate : ¬ LEqv computed literal := by
  intro h
  have e := congrFun (other.sound_lab h) PUnit.unit
  change ({other.interpP (.pop () .unit : Tm sig .pure [] _) PUnit.unit} : Set (PUnit ⊕ PUnit)) =
    {other.interpP (.inl .unit : Tm sig .pure [] (.sum .unit .unit)) PUnit.unit} at e
  have z := Set.singleton_injective e
  simp only [Interp.interpP] at z
  exact Sum.inr_ne_inl z

end SSA.Conservativity.Proofs
