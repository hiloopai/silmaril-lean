module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffAlg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

attribute [csubst] CEffAlgD16.subst_one CEffAlgD16.subst_seq CEffAlgD16.subst_join CEffAlgD16.subst_star
  CEffAlgD16.subst_par CEffAlgD16.subst_act
  CEffAlgD16.subst_observe CEffAlgD16.subst_fork CEffAlgD16.subst_joinT
  CEffAlgD16.subst_detach CEffAlgD16.subst_newlock CEffAlgD16.subst_acquire
  CEffAlgD16.subst_acquire1 CEffAlgD16.subst_release CEffAlgD16.subst_destroy CEffAlgD16.subst_actAny
  CEffAlgD16.subst_joinAny CEffAlgD16.subst_detachAny CEffAlgD16.subst_acquireAny
  CEffAlgD16.subst_acquire1Any CEffAlgD16.subst_releaseAny CEffAlgD16.subst_destroyAny

namespace CEffAlgD16

variable (𝓔 : CEffAlgD16 T) {Γ Δ : Ctx S}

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

theorem le_of_eq (P : CAssnD16 T Γ) {ε ε' : 𝓔.E Γ} (h : ε = ε') : 𝓔.le P ε ε' := h ▸ 𝓔.le_refl P ε

theorem seq_mono_left {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') (δ : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq ε δ) (𝓔.seq ε' δ) :=
  𝓔.seq_mono h (𝓔.le_refl P δ)

theorem seq_mono_right {P : CAssnD16 T Γ} (g : 𝓔.E Γ) {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le P (𝓔.seq g ε) (𝓔.seq g ε') :=
  𝓔.seq_mono (𝓔.le_refl P g) h

variable (𝓔)

/-- (F2): `1 ≤ 1 · δ` -/
theorem one_le_seq (P : CAssnD16 T Γ) (δ : 𝓔.E Γ) : 𝓔.le P 𝓔.one (𝓔.seq 𝓔.one δ) := 𝓔.one_le P _

/-- (F2): `ε · δ ∨ ε' · δ ≤ (ε ∨ ε') · δ` -/
theorem join_seq_le (P : CAssnD16 T Γ) (ε ε' δ : 𝓔.E Γ) :
    𝓔.le P (𝓔.join (𝓔.seq ε δ) (𝓔.seq ε' δ)) (𝓔.seq (𝓔.join ε ε') δ) :=
  𝓔.join_le (seq_mono_left (𝓔.le_join_left P ε ε') δ) (seq_mono_left (𝓔.le_join_right P ε ε') δ)

/-- (F2), (F7): `⟨fork⟩ · (ε_c ∥ ε · δ) ≤ (⟨fork⟩ · (ε_c ∥ ε)) · δ` -/
theorem fork_seq (P : CAssnD16 T Γ) (εc ε δ : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq ε δ))) (𝓔.seq (𝓔.seq 𝓔.fork (𝓔.par εc ε)) δ) :=
  𝓔.le_trans (seq_mono_right 𝓔.fork (𝓔.par_seq P εc ε δ)) (𝓔.seq_assoc P _ _ _)

/-- `⟨detach(a)⟩ · ε ≤ ⟨detach(−)⟩ · ε`, for the newest variable `a` and `ε` over the rest. -/
theorem detach_wk_le (P : CAssnD16 T (.base T.tid :: Γ)) (ε : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq (𝓔.detach (.var .z)) (𝓔.wk ε)) (𝓔.wk (𝓔.seq 𝓔.detachAny ε)) := by
  rw [𝓔.wk_eq (𝓔.seq _ _), 𝓔.subst_seq, 𝓔.subst_detachAny, ← 𝓔.wk_eq]
  exact seq_mono_left (𝓔.detach_le_any P _) _

/-- `ε₂ · (⟨join(a)⟩ · ε) ≤ ε₂ · (⟨join(−)⟩ · ε)`, for the newest variable `a`. -/
theorem joinT_wk_le (P : CAssnD16 T (.base T.tid :: Γ)) (ε₂ ε : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq (𝓔.wk ε₂) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))
      (𝓔.wk (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))) := by
  rw [𝓔.wk_eq (𝓔.seq _ _), 𝓔.subst_seq, 𝓔.subst_seq, 𝓔.subst_joinAny, ← 𝓔.wk_eq, ← 𝓔.wk_eq]
  exact seq_mono_right _ (seq_mono_left (𝓔.joinT_le_any P _) _)

end CEffAlgD16

end Ref

end SSA
