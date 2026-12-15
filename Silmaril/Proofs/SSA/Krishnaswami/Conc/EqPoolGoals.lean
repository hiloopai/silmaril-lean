module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolGoals.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolGoals.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

theorem proof_poolEqAt_of {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hv : CValidReg L s P) (hv' : CValidReg L s' P)
    (h : ∀ γ, PoolEqT T (s.den γ) (s'.den γ)) : PoolEqAt s s' P := fun γ q hq D hD hqD => by
  have s1 : I.Mt.SafeD T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D (s.den γ) q.1 :=
    hv γ q hq D hD hqD
  have s2 : I.Mt.SafeD T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D (s'.den γ) q.1 :=
    hv' γ q hq D hD hqD
  have e := h γ D q.1 hqD (safeD_univ s1) (safeD_univ s2)
  exact ⟨e.1.shows, e.2.shows⟩

theorem proof_val_wk' {A B : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) (b : I.ty B) :
    I.val (v.wk (B := B)) ((γ, b) : I.env (B :: Γ)) = I.val v γ := by
  rw [Model.val_ren, Model.renEnv_wk]

theorem proof_den_seq {A : S.Ty} (c : CTm T Γ (.arr A) .reg) (r : CTm T (A :: Γ) l .reg)
    (γ : I.env Γ) :
    (CTm.slet (.lam r) c).den γ = Tree.bind (c.den γ) fun a => r.den (γ, a) := by
  simp only [CTm.den]

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLe T)

theorem proof_sat_ofPool {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} (hThr : PoolThreadLaws T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, CLaw 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidReg L s P →
      CValidReg L s' P → PoolEqAt s s' P) :
    (EqSem.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax true := by
  refine (sat_ofPool_iff hE hI hW1 hL hdag).2 ?_
  intro Γ l L s s' P₁ hl hv hv'
  cases hl with
  | ax h => exact hIn (.ax h) hv hv'
  | observe _ _ h1 h2 => exact hIn (.observe _ _ h1 h2) hv hv'
  | exhaleWeaken _ _ h1 h2 => exact hIn (.exhaleWeaken _ _ h1 h2) hv hv'
  | newDiscard _ => exact hIn (.newDiscard _) hv hv'
  | inhaleInhale _ => exact hIn (.inhaleInhale _) hv hv'
  | exhaleExhale _ h1 h2 => exact hIn (.exhaleExhale _ h1 h2) hv hv'
  | newCommOp _ => exact hIn (.newCommOp _) hv hv'
  | newCommInhale _ => exact hIn (.newCommInhale _) hv hv'
  | newCommExhale _ h1 => exact hIn (.newCommExhale _ h1) hv hv'
  | newCommObserve _ h1 => exact hIn (.newCommObserve _ h1) hv hv'
  | newCommNew _ => exact hIn (.newCommNew _) hv hv'
  | inhaleExhale _ h1 h2 => exact hIn (.inhaleExhale _ h1 h2) hv hv'
  | newInhaleExhale _ h1 h2 => exact hIn (.newInhaleExhale _ h1 h2) hv hv'
  | newInhale _ h1 => exact hIn (.newInhale _ h1) hv hv'
  | havocIdem _ h1 => exact hIn (.havocIdem _ h1) hv hv'
  | havocAbsorb _ h1 h2 => exact hIn (.havocAbsorb _ h1 h2) hv hv'
  | discard _ h1 h2 => exact hIn (.discard _ h1 h2) hv hv'
  | duplicate _ h1 h2 => exact hIn (.duplicate _ h1 h2) hv hv'
  | commuteRo _ h1 h2 h3 h4 => exact hIn (.commuteRo _ h1 h2 h3 h4) hv hv'
  | forkJoin P Q c r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.forkJoin (P.at γ) (Q.at γ) (c.den γ) (r.den γ)
    have e1 : (CTm.fork P Q c (.join (.var .z) r.wk)).den γ =
        forkT T (P.at γ) (Q.at γ) (c.den γ) fun a => joinT T a (r.den γ) := by
      rw [CTm.den_fork]
      congr 1
      congr 1
      funext a
      rw [CTm.den_join, val_var_z, T.tidN.nm_of, CTm.den_wk]
    have e2 : (CTm.slet (.lam (r.wk (A := .unit))) c).den γ =
        Tree.bind (c.den γ) fun _ => r.den γ := by
      rw [proof_den_seq]
      congr 1
      funext a
      rw [CTm.den_wk]
    rw [e1, e2]
    exact e
  | forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.forkFork (P₁.at γ) (Q₁.at γ) (P₂.at γ) (Q₂.at γ) (c₁.den γ) (c₂.den γ)
      fun a b => r.den ((γ, T.tidN.of a), T.tidN.of b)
    have e1 : (CTm.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)).den γ =
        forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
          forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
            r.den ((γ, T.tidN.of a), T.tidN.of b) := by
      rw [CTm.den_fork]
      congr 1
      congr 1
      funext a
      rw [CTm.den_fork, CTm.den_wk]
      rfl
    have e2 : (CTm.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))).den γ =
        forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
          forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
            r.den ((γ, T.tidN.of a), T.tidN.of b) := by
      rw [CTm.den_fork]
      congr 1
      congr 1
      funext b
      rw [CTm.den_fork, CTm.den_wk]
      show forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) _ = _
      congr 1
      funext a
      rw [CTm.den_ren, Model.renEnv_swap]
    rw [e1, e2]
    exact e
  | forkFirst P Q d r h1 h2 => exact hThr.forkFirst P Q d r h1 h2 hv hv'
  | forkPast P Q c r h1 h2 => exact hThr.forkPast P Q c r h1 h2 hv hv'
  | joinJoin v w r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.joinJoin (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_join] using e
  | detachFork v P Q c r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachFork (T.tidN.nm (I.val v γ)) (P.at γ) (Q.at γ) (c.den γ)
      fun b => r.den (γ, T.tidN.of b)
    have e1 : (CTm.detach v (.fork P Q c r)).den γ =
        detachT T (T.tidN.nm (I.val v γ))
          (forkT T (P.at γ) (Q.at γ) (c.den γ) fun b => r.den (γ, T.tidN.of b)) := by
      rw [CTm.den_detach, CTm.den_fork]
    have e2 : (CTm.fork P Q c (.detach v.wk r)).den γ =
        forkT T (P.at γ) (Q.at γ) (c.den γ) fun b =>
          detachT T (T.tidN.nm (I.val v γ)) (r.den (γ, T.tidN.of b)) := by
      rw [CTm.den_fork]
      congr 1
      congr 1
      funext b
      rw [CTm.den_detach, proof_val_wk']
    rw [e1, e2]
    exact e
  | detachJoin v w r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachJoin (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_join, CTm.den_detach] using e
  | detachDetach v w r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachDetach (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_detach] using e
  | detachNewlock v R r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachNewlock (T.tidN.nm (I.val v γ)) (R.at γ)
      fun ℓ => r.den (γ, T.lckN.of ℓ)
    have e1 : (CTm.detach v (.newlock R r)).den γ =
        detachT T (T.tidN.nm (I.val v γ))
          (newlockT T (R.at γ) fun ℓ => r.den (γ, T.lckN.of ℓ)) := by
      rw [CTm.den_detach, CTm.den_newlock]
      rfl
    have e2 : (CTm.newlock R (.detach v.wk r)).den γ =
        newlockT T (R.at γ) fun ℓ =>
          detachT T (T.tidN.nm (I.val v γ)) (r.den (γ, T.lckN.of ℓ)) := by
      rw [CTm.den_newlock]
      congr 1
      funext ℓ
      rw [CTm.den_detach, proof_val_wk']
    rw [e1, e2]
    exact e
  | detachAcquire v w r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachAcquire (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_acquire, CTm.den_detach] using e
  | detachRelease v w r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachRelease (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_release, CTm.den_detach] using e
  | detachDestroy v w r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.detachDestroy (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_destroy, CTm.den_detach] using e
  | newlockDestroy R r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.newlockDestroy (R.at γ) (s'.den γ)
    have e1 : (CTm.newlock R (.destroy (.var .z) s'.wk)).den γ =
        newlockT T (R.at γ) fun ℓ => destroyT T ℓ (s'.den γ) := by
      rw [CTm.den_newlock]
      congr 1
      funext ℓ
      have hn : T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))) = ℓ := by
        rw [val_var_z]
        exact T.lckN.nm_of ℓ
      rw [CTm.den_destroy, CTm.den_wk]
      show destroyT T (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))))
        (s'.den γ) = _
      rw [hn]
    rw [e1]
    exact e
  | acquireRelease R v r => exact hThr.acquireRelease R v _ hv hv'
  | acquireAcquire v w r =>
    refine proof_poolEqAt_of hv hv' fun γ => ?_
    have e := hThr.acquireAcquire (T.lckN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_acquire] using e

end Assembly

end Ref

end SSA
