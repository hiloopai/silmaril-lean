module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRunsLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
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

section Pool

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

theorem proof_satOrder_pool_iff {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        CLaw 𝓔 Ax (fun j => j.Valid) b L r r' P → (scRuns T).ValidReg L r P →
        (scRuns T).ValidReg L r' P → PoolEqAtRuns r r' P := by
  constructor
  · intro h Γ ξ l L r r' P hl hv hv'
    exact ((ceqRegRuns_pool_iff hE hI hW1 hL).1 (h hl hv hv')).2.2
  · intro h Γ ξ l L r r' P hl hv hv'
    exact (ceqRegRuns_pool_iff hE hI hW1 hL).2 ⟨hv, hv', h hl hv hv'⟩

end Pool

section Thread

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem proof_poolThreadLawsRuns {𝓔 : CEffAlg T} (hF : PoolForkLawsRuns T 𝓔) :
    PoolThreadLawsRuns T 𝓔 where
  forkJoin := hF.forkJoin
  forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r := poolLawRuns_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r
  joinJoin a b r := poolLawRuns_joinJoin hE hW1 a b r
  detachFork a P Q c r := poolLawRuns_detachFork hE hW1 a P Q c r
  detachJoin a b r := poolLawRuns_detachJoin hE hW1 a b r
  detachDetach a b r := poolLawRuns_detachDetach hE hW1 a b r
  detachNewlock a R r := poolLawRuns_detachNewlock hE hW1 a R r
  detachAcquire a ℓ r := poolLawRuns_detachAcquire hE hW1 a ℓ r
  detachRelease a ℓ r := poolLawRuns_detachRelease hE hW1 a ℓ r
  detachDestroy a ℓ r := poolLawRuns_detachDestroy hE hW1 a ℓ r
  newlockDestroy R r := poolLawRuns_newlockDestroy hE hW1 R r
  acquireRelease R v r hv hv' := poolLawRuns_acquireRelease hE hW1 R v r hv hv'
  forkFirst := hF.forkFirst
  forkPast := hF.forkPast

end Thread

theorem proof_poolRoLawsOrder {𝓔 : CEffAlg T} (hEnd : RoEndsTot T 𝓔) (h : PoolRoLawsTrees T) :
    PoolRoLawsOrder T 𝓔 where
  discard {Γ ξ l L A P Q c ε₀} r hd hro hv hv' := fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_wk] at s1 ⊢
    by_cases hs : SSA.Pool.HasStart I.sig (I.lab l) T.sem D q.1
    · exact h.discard hqD ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
        (hEnd hd hro γ q hq D hD hqD _ hs) s1 s2
    · exact ⟨SSA.Pool.LeR.of_not_hasStart hs s1.sup s2.sup, SSA.Pool.LeR.of_not_hasStart hs s2.sup s1.sup⟩
  duplicate {Γ ξ l L A P Q c ε₀} r hd hro hv hv' := fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_seq] at s1 ⊢
    rw [den_seq_diag] at s2 ⊢
    exact h.duplicate (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ))) hqD
      ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hd.2 .ro (𝓔.has_fx.2 hro) γ q hq D hD hqD).2 s1 s2
  commuteRo {Γ ξ l L A B P Q₁ Q₂ c₁ c₂ ε₁ ε₂} r hd₁ hro₁ hd₂ hro₂ hv hv' :=
    fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_seq] at s1 ⊢
    rw [den_seq_seq_swap] at s2 ⊢
    exact h.commuteRo (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ))) hqD
      ((CTm.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
      ((CTm.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hd₁.2 .ro (𝓔.has_fx.2 hro₁) γ q hq D hD hqD).2
      (hd₂.2 .ro (𝓔.has_fx.2 hro₂) γ q hq D hD hqD).2 s1 s2

theorem proof_poolEqAtRuns_ofLaws {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid) b L s s' P₁)
    (hv : (scRuns T).ValidReg L s P₁) (hv' : (scRuns T).ValidReg L s' P₁) :
    PoolEqAtRuns s s' P₁ := by
  cases hl with
  | ax h => exact hIn.ax h hv hv'
  | observe _ _ h1 h2 => exact hIn.observe _ _ h1 h2 hv hv'
  | observeDiscard _ _ => exact hIn.observeDiscard _ _ hv hv'
  | discard _ h1 h2 => exact hRo.discard _ h1 h2 hv hv'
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
  | forkFirst P Q d r h1 hΦ hent h2 => exact hThr.forkFirst P Q d r h1 hΦ hent h2 hv hv'
  | forkPast P Q c r h1 h2 => exact hThr.forkPast P Q c r h1 h2 hv hv'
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

end Ref

end SSA.Vff77e904
