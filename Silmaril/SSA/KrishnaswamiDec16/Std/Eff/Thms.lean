module

public import Silmaril.SSA.KrishnaswamiRevised.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffAlg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Eff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The predicates of each action. -/
def actFxD16 : SEOpD16 → Fx
  | .read => Fx.one
  | .write => Fx.detNb
  | .alloc => Fx.detNb
  | .free => Fx.detNb
  | .flip => ⟨False, False, True⟩

/-- An effect of the standard algebra: the three predicates that have a meaning, and `exec`. -/
structure SFx where
  /-- `ro`, `det`, `nb` -/
  fx : Fx
  /-- no action that is for specification -/
  exec : Prop

namespace SFx

/-- An effect that can be run, with the given predicates. -/
def run (φ : Fx) : SFx := ⟨φ, True⟩

/-- `1` -/
def one : SFx := run Fx.one

/-- The effect with no predicate that has a meaning. -/
def none : SFx := run Fx.none

def detNb : SFx := run Fx.detNb

def nbOnly : SFx := run Fx.nbOnly

/-- The effect of `flip`: `nb` only, and for specification. -/
def spec : SFx := ⟨Fx.nbOnly, False⟩

/-- `ε · ε'`, `ε ∨ ε'` and `ε ∥ ε'` -/
def both (ε ε' : SFx) : SFx := ⟨ε.fx.both ε'.fx, ε.exec ∧ ε'.exec⟩

/-- `ε ≤ ε'`: every predicate of `ε'` holds of `ε`, `exec` among them. -/
def le (ε ε' : SFx) : Prop := ε.fx.le ε'.fx ∧ (ε'.exec → ε.exec)

theorem le_refl (ε : SFx) : ε.le ε := ⟨Fx.le_refl _, id⟩

theorem le.trans {ε ε' ε'' : SFx} (h : ε.le ε') (h' : ε'.le ε'') : ε.le ε'' :=
  ⟨h.1.trans h'.1, fun e => h.2 (h'.2 e)⟩

theorem not_has_none (π : Pred) : ¬ SFx.none.fx.has π := Fx.not_has_none π

theorem has_one (π : Pred) : SFx.one.fx.has π := Fx.has_one π

theorem has_both {ε ε' : SFx} {π : Pred} :
    (ε.both ε').fx.has π ↔ ε.fx.has π ∧ ε'.fx.has π := Fx.has_both

theorem one_le (ε : SFx) : SFx.one.le ε := ⟨Fx.one_le _, fun _ => trivial⟩

theorem both_le_left (ε ε' : SFx) : ε.le (ε.both ε') := ⟨Fx.both_le_left _ _, fun h => h.1⟩

theorem both_le_right (ε ε' : SFx) : ε'.le (ε.both ε') := ⟨Fx.both_le_right _ _, fun h => h.2⟩

theorem le_both {ε ε' δ : SFx} (h : ε.le δ) (h' : ε'.le δ) : (ε.both ε').le δ :=
  ⟨Fx.le_both h.1 h'.1, fun e => ⟨h.2 e, h'.2 e⟩⟩

theorem both_mono {ε₁ ε₁' ε₂ ε₂' : SFx} (h : ε₁.le ε₁') (h' : ε₂.le ε₂') :
    (ε₁.both ε₂).le (ε₁'.both ε₂') :=
  ⟨Fx.both_mono h.1 h'.1, fun e => ⟨h.2 e.1, h'.2 e.2⟩⟩

theorem both_assoc_le (a b c : SFx) : (a.both (b.both c)).le ((a.both b).both c) :=
  ⟨Fx.both_assoc_le _ _ _, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem both_assoc_le' (a b c : SFx) : ((a.both b).both c).le (a.both (b.both c)) :=
  ⟨Fx.both_assoc_le' _ _ _, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem both_comm_le (a b : SFx) : (a.both b).le (b.both a) :=
  ⟨Fx.both_comm_le _ _, fun h => ⟨h.2, h.1⟩⟩

theorem both_distrib_right (a b c : SFx) :
    ((a.both b).both c).le ((a.both c).both (b.both c)) :=
  ⟨Fx.both_distrib_right _ _ _, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩

theorem both_distrib_left (c a b : SFx) :
    (c.both (a.both b)).le ((c.both a).both (c.both b)) :=
  ⟨Fx.both_distrib_left _ _ _, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

end SFx

/-- The effect of each action: its predicates, and `exec` of every action but `flip`. -/
def actSFx : SEOpD16 → SFx
  | .flip => SFx.spec
  | f => SFx.run (actFxD16 f)

variable (𝔸) in
/-- The effect algebra of the standard model: an effect is its three predicates and `exec`. -/
def effD16 : Ref.CEffAlgD16 (thrD16 𝔸) where
  E _ := SFx
  one := SFx.one
  seq := SFx.both
  join := SFx.both
  star ε := ε
  par := SFx.both
  act f _ := actSFx f
  observe := SFx.one
  fork := SFx.nbOnly
  joinT _ := SFx.none
  detach _ := SFx.nbOnly
  newlock := SFx.nbOnly
  acquire _ := SFx.none
  acquire1 _ := SFx.none
  release _ := SFx.nbOnly
  destroy _ := SFx.nbOnly
  wk ε := ε
  le _ ε ε' := ε.le ε'
  pred π ε := ε.fx.has π
  pred_seq _ _ _ h := SFx.has_both.1 h
  pred_join _ _ _ h := SFx.has_both.1 h
  pred_star _ _ h := h
  pred_par _ _ _ h := SFx.has_both.1 h
  pred_wk _ _ h := h
  pred_le _ _ _ _ h h' := h.1.has h'
  ro_act f _ h := by
    cases f with
    | read => exact readOnly_readD16
    | write => exact h.elim
    | alloc => exact h.elim
    | free => exact h.elim
    | flip => exact h.elim
  det_act f _ h := by
    cases f with
    | read => exact deterministic_readD16
    | write => exact deterministic_writeD16
    | alloc => exact deterministic_allocD16
    | free => exact deterministic_freeD16
    | flip => exact h.elim
  pred_fork _ h := h
  not_joinT π _ := SFx.not_has_none π
  pred_detach _ _ h := h
  pred_newlock _ h := h
  not_acquire π _ := SFx.not_has_none π
  not_acquire1 π _ := SFx.not_has_none π
  pred_release _ _ h := h
  pred_destroy _ _ h := h
  le_refl _ ε := SFx.le_refl ε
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
  seq_assoc _ ε ε' ε'' := SFx.both_assoc_le ε ε' ε''
  seq_assoc' _ ε ε' ε'' := SFx.both_assoc_le' ε ε' ε''
  one_seq _ ε := SFx.le_both (SFx.one_le ε) (SFx.le_refl ε)
  one_seq' _ ε := SFx.both_le_right SFx.one ε
  seq_one _ ε := SFx.le_both (SFx.le_refl ε) (SFx.one_le ε)
  seq_one' _ ε := SFx.both_le_left ε SFx.one
  seq_mono h h' := SFx.both_mono h h'
  le_join_left _ ε ε' := SFx.both_le_left ε ε'
  le_join_right _ ε ε' := SFx.both_le_right ε ε'
  join_le h h' := SFx.le_both h h'
  join_seq _ ε ε' δ := SFx.both_distrib_right ε ε' δ
  seq_join _ δ ε ε' := SFx.both_distrib_left δ ε ε'
  one_le _ ε := SFx.one_le ε
  star_unfold _ ε := SFx.le_both (SFx.one_le ε) (SFx.le_both (SFx.le_refl ε) (SFx.le_refl ε))
  act_congr _ _ _ _ _ := SFx.le_refl _
  joinT_congr _ _ _ _ := SFx.le_refl _
  detach_congr _ _ _ _ := SFx.le_refl _
  acquire_congr _ _ _ _ := SFx.le_refl _
  acquire1_congr _ _ _ _ := SFx.le_refl _
  release_congr _ _ _ _ := SFx.le_refl _
  destroy_congr _ _ _ _ := SFx.le_refl _
  pred_one π := SFx.has_one π
  pred_seq_mk _ _ _ h h' := SFx.has_both.2 ⟨h, h'⟩
  pred_join_mk _ _ _ h h' := SFx.has_both.2 ⟨h, h'⟩
  pred_star_mk _ _ h := h
  pred_subst _ _ _ := Iff.rfl
  ro_observe := trivial
  det_observe := trivial
  nb_act f _ := by cases f <;> trivial
  nb_observe := trivial
  le_env h _ := h
  exec ε := ε.exec
  exec_one := trivial
  exec_seq _ _ := Iff.rfl
  exec_join _ _ := Iff.rfl
  exec_star _ := Iff.rfl
  exec_par _ _ := Iff.rfl
  exec_le _ _ _ h h' := h.2 h'
  exec_subst _ _ := Iff.rfl
  exec_observe := trivial
  not_exec_flip _ := id
  exec_fork := trivial
  exec_joinT _ := trivial
  exec_detach _ := trivial
  exec_newlock := trivial
  exec_acquire _ := trivial
  exec_acquire1 _ := trivial
  exec_release _ := trivial
  exec_destroy _ := trivial
  wk_bound _ ε := ⟨ε, SFx.le_refl _, fun _ => Iff.rfl, Iff.rfl⟩
  par_assoc _ ε ε' ε'' := SFx.both_assoc_le ε ε' ε''
  par_assoc' _ ε ε' ε'' := SFx.both_assoc_le' ε ε' ε''
  par_comm _ ε ε' := SFx.both_comm_le ε ε'
  par_mono h h' := SFx.both_mono h h'
  seq_le_par _ ε ε' := SFx.le_refl (ε.both ε')
  acquire1_le _ _ := SFx.le_refl _
  par_seq _ εc ε δ := SFx.both_assoc_le εc ε δ
  pred_par_mk _ _ _ h h' := SFx.has_both.2 ⟨h, h'⟩
  nb_fork := trivial
  nb_detach _ := trivial
  nb_newlock := trivial
  nb_release _ := trivial
  nb_destroy _ := trivial
  actAny f := actSFx f
  joinAny := SFx.none
  detachAny := SFx.nbOnly
  acquireAny := SFx.none
  acquire1Any := SFx.none
  releaseAny := SFx.nbOnly
  destroyAny := SFx.nbOnly
  act_le_any _ f _ := SFx.le_refl (actSFx f)
  joinT_le_any _ _ := SFx.le_refl _
  detach_le_any _ _ := SFx.le_refl _
  acquire_le_any _ _ := SFx.le_refl _
  acquire1_le_any _ _ := SFx.le_refl _
  release_le_any _ _ := SFx.le_refl _
  destroy_le_any _ _ := SFx.le_refl _
  subst_actAny _ _ := rfl
  subst_joinAny _ := rfl
  subst_detachAny _ := rfl
  subst_acquireAny _ := rfl
  subst_acquire1Any _ := rfl
  subst_releaseAny _ := rfl
  subst_destroyAny _ := rfl

/-- The meaning of an effect of the algebra is its three predicates. -/
theorem eff_fxD16 {Γ : Ctx sigD16} (ε : (effD16 𝔸).E Γ) : (effD16 𝔸).fx ε = ε.fx := rfl

end Std

end SSA
