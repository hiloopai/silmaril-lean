module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolGoals.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolGoals.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLe T)

theorem proof_sat_ofPoolS {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} (hThr : PoolThreadLawsS T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, CLaw 𝓔 Ax (fun j => j.ValidSeg Es) false L s s' P → CValidReg L s P →
      CValidReg L s' P → Designated.SC.PoolEqAt s s' P) :
    SC.EqSem.Sat (Designated.SC.EqSem.ofPool T hE hI hW1 hL hdag) Es 𝓔 Ax true := by
  refine (sat_ofPoolS_iff hE hI hW1 hL hdag).2 ?_
  intro Γ ξ l L s s' P₁ hl hv hv'
  cases hl with
  | ax h => exact hIn (.ax h) hv hv'
  | observe _ _ h1 h2 => exact hIn (.observe _ _ h1 h2) hv hv'
  | observeDiscard _ _ => exact hIn (.observeDiscard _ _) hv hv'
  | discard _ h1 h2 => exact hIn (.discard _ h1 h2) hv hv'
  | duplicate _ h1 h2 => exact hIn (.duplicate _ h1 h2) hv hv'
  | commuteRo _ h1 h2 h3 h4 => exact hIn (.commuteRo _ h1 h2 h3 h4) hv hv'
  | forkJoin P Q c r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    rw [den_forkJoin, den_seq_wk]
    exact hThr.forkJoin (P.at γ) (Q.at γ) (c.den γ) (r.den γ) (CTm.den_childStops c γ)
  | forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    rw [den_forkFork, den_forkFork_swap]
    exact hThr.forkFork (P₁.at γ) (Q₁.at γ) (P₂.at γ) (Q₂.at γ) (c₁.den γ) (c₂.den γ)
      fun a b => r.den ((γ, T.tidN.of a), T.tidN.of b)
  | forkFirst P Q d r h1 hΦ hent h2 => exact hThr.forkFirst P Q d r h1 hΦ hent h2 hv hv'
  | forkPast P Q c r h1 h2 => exact hThr.forkPast P Q c r h1 h2 hv hv'
  | joinJoin v w r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.joinJoin (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_join] using e
  | detachFork v P Q c r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    rw [den_detachFork, den_forkDetach]
    exact hThr.detachFork (T.tidN.nm (I.val v.lg γ)) (P.at γ) (Q.at γ) (c.den γ)
      fun b => r.den (γ, T.tidN.of b)
  | detachJoin v w r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachJoin (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_join, CTm.den_detach] using e
  | detachDetach v w r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachDetach (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_detach] using e
  | detachNewlock v R r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    rw [den_detachNewlock, den_newlockDetach]
    exact hThr.detachNewlock (T.tidN.nm (I.val v.lg γ)) (R.at γ)
      fun ℓ => r.den (γ, T.lckN.of ℓ)
  | detachAcquire v w r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachAcquire (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_acquire, CTm.den_detach] using e
  | detachRelease v w r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachRelease (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_release, CTm.den_detach] using e
  | detachDestroy v w r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachDestroy (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_destroy, CTm.den_detach] using e
  | newlockDestroy R r =>
    refine Designated.Ref.poolEqAt_of hv hv' fun γ => ?_
    rw [den_newlockDestroy]
    exact hThr.newlockDestroy (R.at γ) (s'.den γ)
  | acquireRelease R v r => exact hThr.acquireRelease R v _ hv hv'

end Assembly

end Ref

end SSA.Vff77e904
