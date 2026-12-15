module

public import Silmaril.SSA.Krishnaswami.Conc.MetaAttr.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffAlg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEff.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Consequences of the laws of the effect algebra (notes/concurrent/syntax.md 1.5)

What the syntactic properties of `Conc/Meta*.lean` use of (F1) to (F8), in the shapes of the rules.

* `CEffAlg.fx_subst`, `CEffAlg.fx_wk_eq`, `CEffAlg.fx_seq_eq`, `CEffAlg.fx_join_eq`: the meaning of an effect,
  as an equality.  The effect of a label is its meaning (`LTyR.arr A P φ`, with `φ : Fx`), so the
  rules `⇒-intro`, `jump`, `then` and `ro-inv` need both directions of (F5).
* `CEffAlg.subst_wk`, `CEffAlg.wk_seq`, `CEffAlg.wk_one`: weakening, which is a substitution.
* `CEffAlg.ren`: the renaming of an effect.
* `CEffAlg.seq_mono_left`, `CEffAlg.seq_mono_right`, `CEffAlg.one_le_seq`, `CEffAlg.join_seq_le`,
  `CEffAlg.fork_seq`: what (S13) uses of (F1), (F2) and (F7).
* `CEffAlg.detach_wk_le`, `CEffAlg.joinT_wk_le`: how `sub-effect` takes the thread out of an effect.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

attribute [csubst] CEffAlg.subst_one CEffAlg.subst_seq CEffAlg.subst_join CEffAlg.subst_star
  CEffAlg.subst_par CEffAlg.subst_act CEffAlg.subst_inhale CEffAlg.subst_exhale
  CEffAlg.subst_observe CEffAlg.subst_new CEffAlg.subst_fork CEffAlg.subst_joinT
  CEffAlg.subst_detach CEffAlg.subst_newlock CEffAlg.subst_acquire
  CEffAlg.subst_acquire1 CEffAlg.subst_release CEffAlg.subst_destroy CEffAlg.subst_actAny
  CEffAlg.subst_joinAny CEffAlg.subst_detachAny CEffAlg.subst_acquireAny
  CEffAlg.subst_acquire1Any CEffAlg.subst_releaseAny CEffAlg.subst_destroyAny

/-- A substitution after weakening is weakening after the substitution. -/
theorem Subst.wk_comp_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) :
    (Subst.ofRen (Ren.wk (A := A))).comp σ.lift = σ.comp (Subst.ofRen Ren.wk) := by
  funext B x
  simp only [Subst.comp, Subst.ofRen, Tm.subst, Tm.subst_ofRen, Tm.up_pure]
  rfl

namespace CEffAlg

variable (𝓔 : CEffAlg T) {Γ Δ : Ctx S}

/-- The meaning of an effect is kept by a substitution. -/
@[csubst] theorem fx_subst (σ : Subst Γ Δ) (ε : 𝓔.E Γ) : 𝓔.fx (𝓔.subst σ ε) = 𝓔.fx ε := by
  show Fx.mk _ _ _ = Fx.mk _ _ _
  rw [propext (𝓔.pred_subst .ro σ ε), propext (𝓔.pred_subst .det σ ε),
    propext (𝓔.pred_subst .nb σ ε)]

/-- Substitution under a binder, of an effect that does not mention the bound variable. -/
@[csubst] theorem subst_wk {A : S.Ty} (σ : Subst Γ Δ) (ε : 𝓔.E Γ) :
    𝓔.subst (σ.lift (A := A)) (𝓔.wk ε) = 𝓔.wk (𝓔.subst σ ε) := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_subst, 𝓔.subst_subst, Subst.wk_comp_lift]

/-- `ε[ρ]`, for a renaming. -/
def ren (ρ : Ren Γ Δ) (ε : 𝓔.E Γ) : 𝓔.E Δ := 𝓔.subst (Subst.ofRen ρ) ε

/-- The meaning of a weakened effect is the meaning of the effect. -/
theorem fx_wk_eq {A : S.Ty} (δ : 𝓔.E Γ) : 𝓔.fx (𝓔.wk (A := A) δ) = 𝓔.fx δ := by
  rw [𝓔.wk_eq, 𝓔.fx_subst]

/-- Weakening goes inside `·`. -/
theorem wk_seq {A : S.Ty} (ε δ : 𝓔.E Γ) :
    𝓔.seq (𝓔.wk (A := A) ε) (𝓔.wk δ) = 𝓔.wk (𝓔.seq ε δ) := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_seq]

theorem wk_one {A : S.Ty} : 𝓔.wk (A := A) (𝓔.one (Γ := Γ)) = 𝓔.one := by
  rw [𝓔.wk_eq, 𝓔.subst_one]

/-- (F5): the meaning of `ε · ε'` is the conjunction of the meanings. -/
theorem fx_seq_eq (ε ε' : 𝓔.E Γ) : 𝓔.fx (𝓔.seq ε ε') = (𝓔.fx ε).both (𝓔.fx ε') := by
  show Fx.mk _ _ _ = Fx.mk _ _ _
  congr 1 <;> exact propext ⟨𝓔.pred_seq _ _ _, fun h => 𝓔.pred_seq_mk _ _ _ h.1 h.2⟩

/-- (F5): the meaning of `ε ∨ ε'` is the conjunction of the meanings. -/
theorem fx_join_eq (ε ε' : 𝓔.E Γ) : 𝓔.fx (𝓔.join ε ε') = (𝓔.fx ε).both (𝓔.fx ε') := by
  show Fx.mk _ _ _ = Fx.mk _ _ _
  congr 1 <;> exact propext ⟨𝓔.pred_join _ _ _, fun h => 𝓔.pred_join_mk _ _ _ h.1 h.2⟩

variable {𝓔}

theorem le_of_eq (P : CAssn T Γ) {ε ε' : 𝓔.E Γ} (h : ε = ε') : 𝓔.le P ε ε' := h ▸ 𝓔.le_refl P ε

theorem seq_mono_left {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') (δ : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq ε δ) (𝓔.seq ε' δ) :=
  𝓔.seq_mono h (𝓔.le_refl P δ)

theorem seq_mono_right {P : CAssn T Γ} (g : 𝓔.E Γ) {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le P (𝓔.seq g ε) (𝓔.seq g ε') :=
  𝓔.seq_mono (𝓔.le_refl P g) h

variable (𝓔)

/-- (F2): `1 ≤ 1 · δ` -/
theorem one_le_seq (P : CAssn T Γ) (δ : 𝓔.E Γ) : 𝓔.le P 𝓔.one (𝓔.seq 𝓔.one δ) := 𝓔.one_le P _

/-- (F2): `ε · δ ∨ ε' · δ ≤ (ε ∨ ε') · δ` -/
theorem join_seq_le (P : CAssn T Γ) (ε ε' δ : 𝓔.E Γ) :
    𝓔.le P (𝓔.join (𝓔.seq ε δ) (𝓔.seq ε' δ)) (𝓔.seq (𝓔.join ε ε') δ) :=
  𝓔.join_le (seq_mono_left (𝓔.le_join_left P ε ε') δ) (seq_mono_left (𝓔.le_join_right P ε ε') δ)

/-- (F2), (F7): `⟨fork⟩ · (ε_c ∥ ε · δ) ≤ (⟨fork⟩ · (ε_c ∥ ε)) · δ` -/
theorem fork_seq (P : CAssn T Γ) (εc ε δ : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq ε δ))) (𝓔.seq (𝓔.seq 𝓔.fork (𝓔.par εc ε)) δ) :=
  𝓔.le_trans (seq_mono_right 𝓔.fork (𝓔.par_seq P εc ε δ)) (𝓔.seq_assoc P _ _ _)

/-- `⟨detach(a)⟩ · ε ≤ ⟨detach(−)⟩ · ε`, for the newest variable `a` and `ε` over the rest. -/
theorem detach_wk_le (P : CAssn T (.base T.tid :: Γ)) (ε : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq (𝓔.detach (.var .z)) (𝓔.wk ε)) (𝓔.wk (𝓔.seq 𝓔.detachAny ε)) := by
  rw [𝓔.wk_eq (𝓔.seq _ _), 𝓔.subst_seq, 𝓔.subst_detachAny, ← 𝓔.wk_eq]
  exact seq_mono_left (𝓔.detach_le_any P _) _

/-- `ε₂ · (⟨join(a)⟩ · ε) ≤ ε₂ · (⟨join(−)⟩ · ε)`, for the newest variable `a`. -/
theorem joinT_wk_le (P : CAssn T (.base T.tid :: Γ)) (ε₂ ε : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq (𝓔.wk ε₂) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))
      (𝓔.wk (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))) := by
  rw [𝓔.wk_eq (𝓔.seq _ _), 𝓔.subst_seq, 𝓔.subst_seq, 𝓔.subst_joinAny, ← 𝓔.wk_eq, ← 𝓔.wk_eq]
  exact seq_mono_right _ (seq_mono_left (𝓔.joinT_le_any P _) _)

end CEffAlg

end Ref

end SSA
