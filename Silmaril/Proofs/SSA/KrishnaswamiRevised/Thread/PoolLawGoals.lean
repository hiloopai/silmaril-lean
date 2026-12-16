module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetachFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetachFork.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

theorem proof_poolLaw_acquireReleaseRev (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg)
    (hv : CValidRegRev L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockARev 1 one_pos (le_refl 1) v R)).star F))
    (hv' : CValidRegRev L r (((obsA T Γ m O).star (lockARev 1 one_pos (le_refl 1) v R)).star F)) :
    PoolEqAt (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockARev 1 one_pos (le_refl 1) v R)).star F) :=
  fun γ q hq D hD hqD => by
    have s1 : I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D
        ((CTm.acquire v (.release v r)).den γ) q.1 := hv γ q hq D hD hqD
    have s2 : I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D (r.den γ) q.1 :=
      hv' γ q hq D hD hqD
    rw [CTm.den_acquire, CTm.den_release] at s1 ⊢
    obtain ⟨x, f, ⟨o, lk, ho, hlk, hj₁⟩, -, hj⟩ := hq
    have hx : x.1 = cellAt 1 one_pos (le_refl 1) false v R γ := by
      have h := hj₁.1
      rw [ho.1] at h
      exact (join_func h (join_comm (join_emp lk.1))).trans hlk.1
    have hfull : Join f.1 (cell W (T.lckN.nm (I.val v γ)) (LCell.full false (R.at γ))) q.1 := by
      have h := join_comm hj.1
      rw [hx] at h
      exact h
    have e := Pool.EquivSRev.acquire_release hW1 (Model.mt_equivariant hE) T.sem_smul hfull
      (safeD_univRev s1) (safeD_univRev s2)
    exact ⟨e.1.shows, e.2.shows⟩

end Ref

end SSA
