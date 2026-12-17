module

public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsLaw.Defs

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

namespace SSA.Vaa55df56.Proofs

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref (CJudg CEffAlg CLaw PoolThreadLawsRuns PoolRoLawsOrder)
open _root_.SSA.Ref (PoolInnerLawsRuns poolEqAtRuns_of)
open _root_.SSA.V8360033b.Ref.CJudg (ValidT validT_scTot)
open _root_.SSA.V8360033b.SC.EqSemRuns (SatOrderIn)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

open SSA.Vaa55df56.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem poolEqAtRuns_ofLawsIn {𝓔 : CEffAlg T} {Ax : CAx T} {Rt : Designated.Ref.SafeRel T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hTot : PoolTotLaws T 𝓔 Rt)
    (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => ValidT Rt j) b L s s' P₁)
    (hv : (scRuns T).ValidReg L s P₁) (hv' : (scRuns T).ValidReg L s' P₁) :
    PoolEqAtRuns s s' P₁ := by
  cases hl with
  | ax h => exact hIn.ax h hv hv'
  | observe _ _ h1 h2 => exact hIn.observe _ _ h1 h2 hv hv'
  | observeDiscard _ _ => exact hIn.observeDiscard _ _ hv hv'
  | discard _ h1 h2 => exact hTot.discard _ h1 h2 hv hv'
  | duplicate _ h1 h2 => exact hRo.duplicate _ h1 h2 hv hv'
  | commuteRo _ h1 h2 h3 h4 => exact hRo.commuteRo _ h1 h2 h3 h4 hv hv'
  | forkJoin P Q c r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    rw [den_forkJoin, den_seq_wk]
    exact hThr.forkJoin (P.at γ) (Q.at γ) (c.den γ) (r.den γ) (CTm.den_childStops c γ)
  | forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    rw [den_forkFork, den_forkFork_swap]
    exact hThr.forkFork (P₁.at γ) (Q₁.at γ) (P₂.at γ) (Q₂.at γ) (c₁.den γ) (c₂.den γ)
      fun a b => r.den ((γ, T.tidN.of a), T.tidN.of b)
  | forkFirst P Q d r h1 hΦ hent h2 => exact hTot.forkFirst P Q d r h1 hΦ hent h2 hv hv'
  | forkPast P Q c r h1 h2 => exact hTot.forkPast P Q c r h1 h2 hv hv'
  | joinJoin v w r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    have e := hThr.joinJoin (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_join] using e
  | detachFork v P Q c r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    rw [den_detachFork, den_forkDetach]
    exact hThr.detachFork (T.tidN.nm (I.val v.lg γ)) (P.at γ) (Q.at γ) (c.den γ)
      fun b => r.den (γ, T.tidN.of b)
  | detachJoin v w r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    have e := hThr.detachJoin (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_join, CTm.den_detach] using e
  | detachDetach v w r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    have e := hThr.detachDetach (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_detach] using e
  | detachNewlock v R r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    rw [den_detachNewlock, den_newlockDetach]
    exact hThr.detachNewlock (T.tidN.nm (I.val v.lg γ)) (R.at γ)
      fun ℓ => r.den (γ, T.lckN.of ℓ)
  | detachAcquire v w r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    have e := hThr.detachAcquire (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_acquire, CTm.den_detach] using e
  | detachRelease v w r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    have e := hThr.detachRelease (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_release, CTm.den_detach] using e
  | detachDestroy v w r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    have e := hThr.detachDestroy (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm.den_destroy, CTm.den_detach] using e
  | newlockDestroy R r =>
    refine poolEqAtRuns_of hv hv' fun γ => ?_
    rw [den_newlockDestroy]
    exact hThr.newlockDestroy (R.at γ) (s'.den γ)
  | acquireRelease R v r => exact hThr.acquireRelease R v _ hv hv'

theorem poolEqAtRuns_ofLaws {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid) b L s s' P₁)
    (hv : (scRuns T).ValidReg L s P₁) (hv' : (scRuns T).ValidReg L s' P₁) :
    PoolEqAtRuns s s' P₁ :=
  poolEqAtRuns_ofLawsIn (Rt := scTot T) hThr hRo
    ⟨fun r hd hro => hRo.discard r ((validT_scTot _).1 hd) hro,
      fun {_ _ _ _ _ _ _} P Q {_ _ _} d r hc hΦ hent hct =>
        hThr.forkFirst P Q d r hc hΦ hent ((validT_scTot _).1 hct),
      fun {_ _ _ _ _ _} P Q c {_ _ _} r hd hdt =>
        hThr.forkPast P Q c r hd ((validT_scTot _).1 hdt)⟩
    hIn (hl.mono fun j hj => (validT_scTot j).2 hj) hv hv'

end Ref
end SSA.Vaa55df56.Proofs
