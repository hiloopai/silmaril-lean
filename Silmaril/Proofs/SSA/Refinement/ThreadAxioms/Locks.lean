module

public import Silmaril.SSA.Refinement.ThreadAxioms.Defs
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms
import Silmaril.SSA.Refinement.NoFault.Bridge.Laws.Thms
import Silmaril.SSA.Refinement.OpenLock.Whole.Thms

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

theorem newlockDestroy {P₀ : CAssn T Γ}
    (R : FmlIn T Γ) (r : CTm T Γ ξ l .reg) :
    OnDomain (.newlock R (.destroy (.var .z) r.wk)) r P₀ := by
  intro γ q hq D hD hqD s1 s2
  have e1 : (CTm.newlock R (.destroy (.var .z) r.wk)).den γ =
      newlockT T (R.at γ) fun ℓ => destroyT T ℓ (r.den γ) := by
    rw [CTm.den_newlock]
    congr 1
    funext ℓ
    have hn : T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))) = ℓ := by
      rw [val_var_z]
      exact T.lckN.nm_of ℓ
    rw [CTm.den_destroy, CTm.den_wk]
    show destroyT T (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))))
      (r.den γ) = _
    rw [hn]
  rw [e1] at s1 ⊢
  exact Refinement.NoFault.EquivS.newlock_destroy hw (Model.mt_equivariant he) T.sem_smul s1 s2

theorem acquireRelease {F : CAssn T Γ}
    {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg) :
    OnDomain (.acquire v (.release v r)) r
        (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) := by
  intro γ q hq D hD hqD s1 s2
  rw [CTm.den_acquire, CTm.den_release] at s1 ⊢
  obtain ⟨x, f, ⟨o, lk, ho, hlk, hj₁⟩, -, hj⟩ := hq
  have hx : x.1 = cellAt 1 one_pos (le_refl 1) false v.lg R γ := by
    have h := hj₁.1
    rw [ho.1] at h
    exact (join_func h (join_comm (join_emp lk.1))).trans hlk.1
  have hfull : Join f.1 (cell W (T.lckN.nm (I.val v.lg γ)) (LCell.full false (R.at γ))) q.1 := by
    have h := join_comm hj.1
    rw [hx] at h
    exact h
  exact Refinement.OpenLock.Whole.acquire_release hw (Model.mt_equivariant he) T.sem_smul hfull s1 s2

theorem acquireAcquire {P₀ : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (guard : SwapGuard (ξ := ξ) v w P₀) :
    OnDomain (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P₀ := by
  intro γ q hq D hD hqD s1 s2
  simp only [CTm.den_acquire] at s1 s2 ⊢
  by_cases eq : T.lckN.nm (I.val v.lg γ) = T.lckN.nm (I.val w.lg γ)
  · rw [eq] at s1 ⊢
    exact ⟨Refinement.NoFault.On.refl s1, Refinement.NoFault.On.refl s1⟩
  obtain ⟨_, _, one⟩ := (guard γ q hq).resolve_left eq
  exact Refinement.OpenLock.Whole.acquire_acquire hw (Model.mt_equivariant he) T.sem_smul eq one s1 s2

end Proofs

end Ref.ThreadAxioms

end SSA.Interpreted
