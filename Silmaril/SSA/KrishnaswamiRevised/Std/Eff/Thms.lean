module

public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffAlg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Eff.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- In the revised standard model an effect is its three predicates. Every subeffect
judgement holds at a precondition entailing bottom. Otherwise the order is `Fx.le`. -/
def effRev : Ref.CEffAlgRev (thr 𝔸) where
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
  le P ε ε' := P.Entails .bot ∨ ε.le ε'
  pred π ε := ε.has π
  pred_seq _ _ _ h := Fx.has_both.1 h
  pred_join _ _ _ h := Fx.has_both.1 h
  pred_star _ _ h := h
  pred_par _ _ _ h := Fx.has_both.1 h
  pred_wk _ _ h := h
  pred_le _ _ _ _ h hP h' := (h.resolve_left hP).has h'
  ro_act f v h := (eff 𝔸).ro_act f v h
  det_act f v h := (eff 𝔸).det_act f v h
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
  le_refl _ ε := .inr (Fx.le_refl ε)
  le_trans h h' := h.elim .inl fun h => h'.elim .inl fun h' => .inr (h.trans h')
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
  le_subst := @fun _ _ _ _ _ _ h => h.imp (fun hP _ _ hw => hP _ hw) id
  seq_assoc _ ε ε' ε'' := .inr (Fx.both_assoc_le ε ε' ε'')
  seq_assoc' _ ε ε' ε'' := .inr (Fx.both_assoc_le' ε ε' ε'')
  one_seq _ ε := .inr (Fx.le_both (Fx.one_le ε) (Fx.le_refl ε))
  one_seq' _ ε := .inr (Fx.both_le_right Fx.one ε)
  seq_one _ ε := .inr (Fx.le_both (Fx.le_refl ε) (Fx.one_le ε))
  seq_one' _ ε := .inr (Fx.both_le_left ε Fx.one)
  seq_mono h h' := h.elim .inl fun h => h'.elim .inl fun h' => .inr (Fx.both_mono h h')
  le_join_left _ ε ε' := .inr (Fx.both_le_left ε ε')
  le_join_right _ ε ε' := .inr (Fx.both_le_right ε ε')
  join_le h h' := h.elim .inl fun h => h'.elim .inl fun h' => .inr (Fx.le_both h h')
  join_seq _ ε ε' δ := .inr (Fx.both_distrib_right ε ε' δ)
  seq_join _ δ ε ε' := .inr (Fx.both_distrib_left δ ε ε')
  one_le _ ε := .inr (Fx.one_le ε)
  star_unfold _ ε := .inr (Fx.le_both (Fx.one_le ε) (Fx.le_both (Fx.le_refl ε) (Fx.le_refl ε)))
  act_congr _ _ _ _ _ := .inr (Fx.le_refl _)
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
  le_frame := @fun _ _ _ _ _ h =>
    h.imp (fun hP γ _ hw => by obtain ⟨_, _, hp, _, _⟩ := hw; exact (hP γ hp).elim) id
  le_bot _ _ hP := .inl hP
  le_conseq h hP' := h.imp (fun hP γ _ hw => hP γ (hP' γ hw)) id
  par_assoc _ ε ε' ε'' := .inr (Fx.both_assoc_le ε ε' ε'')
  par_assoc' _ ε ε' ε'' := .inr (Fx.both_assoc_le' ε ε' ε'')
  par_comm _ ε ε' := .inr (Fx.both_comm_le ε ε')
  par_mono h h' := h.elim .inl fun h => h'.elim .inl fun h' => .inr (Fx.both_mono h h')
  seq_le_par _ ε ε' := .inr (Fx.le_refl (ε.both ε'))
  acquire1_le _ _ := .inr (Fx.le_none _)
  par_seq _ εc ε δ := .inr (Fx.both_assoc_le εc ε δ)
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
  act_le_any _ f _ := .inr (Fx.le_refl (actFx f))
  joinT_le_any _ _ := .inr (Fx.le_refl _)
  detach_le_any _ _ := .inr (Fx.le_refl _)
  acquire_le_any _ _ := .inr (Fx.le_refl _)
  acquire1_le_any _ _ := .inr (Fx.le_refl _)
  release_le_any _ _ := .inr (Fx.le_refl _)
  destroy_le_any _ _ := .inr (Fx.le_refl _)
  subst_actAny _ _ := rfl
  subst_joinAny _ := rfl
  subst_detachAny _ := rfl
  subst_acquireAny _ := rfl
  subst_acquire1Any _ := rfl
  subst_releaseAny _ := rfl
  subst_destroyAny _ := rfl

/-- The meaning of an effect of the algebra is the effect. -/
theorem eff_fxRev {Γ : Ctx sig} (ε : (effRev 𝔸).E Γ) : (effRev 𝔸).fx ε = ε := rfl

end Std

end SSA
