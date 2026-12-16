module

public import Silmaril.SSA.Refinement.ThreadAxioms.Defs
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms
import Silmaril.SSA.Refinement.Reorder.Handles.Thms

/-! Adapted from Neel Krishnaswami’s `EqPoolGoals` and `PoolLawGoals` at `146c6de8`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open SC Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref.ThreadAxioms

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

namespace Proofs

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W)

include he hw

theorem detachJoin {P₀ : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.join w r)) (.join w (.detach v r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  simp only [CTm.den_join, CTm.den_detach] at s1 s2 ⊢
  exact Refinement.Reorder.detach_past (k := .join) hw (Model.mt_equivariant he) T.sem_smul
    (by simp) (by simp) s1 s2

theorem detachDetach {P₀ : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.detach w r)) (.detach w (.detach v r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  simp only [CTm.den_detach] at s1 s2 ⊢
  exact Refinement.Reorder.detach_past (k := .detach) hw (Model.mt_equivariant he) T.sem_smul
    (by simp) (by simp) s1 s2

theorem detachAcquire {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.acquire w r)) (.acquire w (.detach v r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  simp only [CTm.den_acquire, CTm.den_detach] at s1 s2 ⊢
  exact Refinement.Reorder.detach_past (k := .acquire) hw (Model.mt_equivariant he) T.sem_smul
    (by simp) (by simp) s1 s2

theorem detachRelease {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.release w r)) (.release w (.detach v r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  simp only [CTm.den_release, CTm.den_detach] at s1 s2 ⊢
  exact Refinement.Reorder.detach_past (k := .release) hw (Model.mt_equivariant he) T.sem_smul
    (by simp) (by simp) s1 s2

theorem detachDestroy {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) :
    OnDomain (.detach v (.destroy w r)) (.destroy w (.detach v r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  simp only [CTm.den_destroy, CTm.den_detach] at s1 s2 ⊢
  exact Refinement.Reorder.detach_past (k := .destroy) hw (Model.mt_equivariant he) T.sem_smul
    (by simp) (by simp) s1 s2

theorem detachNewlock {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (R : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) ξ.c l .reg) :
    OnDomain (.detach v (.newlock R r)) (.newlock R (.detach v.wk r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  have e1 : (CTm.detach v (.newlock R r)).den γ =
      detachT T (T.tidN.nm (I.val v.lg γ))
        (newlockT T (R.at γ) fun ℓ => r.den (γ, T.lckN.of ℓ)) := by
    rw [CTm.den_detach, CTm.den_newlock]
    rfl
  have e2 : (CTm.newlock R (.detach v.wk r)).den γ =
      newlockT T (R.at γ) fun ℓ =>
        detachT T (T.tidN.nm (I.val v.lg γ)) (r.den (γ, T.lckN.of ℓ)) := by
    rw [CTm.den_newlock]
    congr 1
    funext ℓ
    rw [CTm.den_detach, Interpretation.val_lg_wk]
  rw [e1] at s1 ⊢
  rw [e2] at s2 ⊢
  exact Refinement.Reorder.detach_past (k := .newlock) hw (Model.mt_equivariant he) T.sem_smul
    (by simp) (by simp) s1 s2

theorem detachFork {P₀ : CAssn T Γ}
    (v : Tm S .pure ξ.ctx (.base T.tid)) (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: Γ) ξ.c l .reg) :
    OnDomain (.detach v (.fork P Q c r)) (.fork P Q c (.detach v.wk r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  have e1 : (CTm.detach v (.fork P Q c r)).den γ =
      detachT T (T.tidN.nm (I.val v.lg γ))
        (forkT T (P.at γ) (Q.at γ) (c.den γ) fun b => r.den (γ, T.tidN.of b)) := by
    rw [CTm.den_detach, CTm.den_fork]
  have e2 : (CTm.fork P Q c (.detach v.wk r)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) fun b =>
        detachT T (T.tidN.nm (I.val v.lg γ)) (r.den (γ, T.tidN.of b)) := by
    rw [CTm.den_fork]
    congr 1
    congr 1
    funext b
    rw [CTm.den_detach, Interpretation.val_lg_wk]
  rw [e1] at s1 ⊢
  rw [e2] at s2 ⊢
  exact Refinement.Reorder.detach_fork hw (Model.mt_equivariant he) T.sem_smul s1 s2

theorem joinJoin {P₀ : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm T Γ ξ l .reg) :
    OnDomain (.join v (.join w r)) (.join w (.join v r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  simp only [CTm.den_join] at s1 s2 ⊢
  exact Refinement.Reorder.join_join hw (Model.mt_equivariant he) T.sem_smul s1 s2

end Proofs

end Ref.ThreadAxioms

end SSA.Interpreted
