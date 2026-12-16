module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolGoals.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolGoals.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem proof_poolEqAt_of9BA {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P)
    (h : ∀ γ, PoolEqTD16 T (s.den γ) (s'.den γ)) : PoolEqAt9BA s s' P := fun γ q hq D hD hqD => by
  have s1 : I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D (s.den γ) q.1 :=
    hv γ q hq D hD hqD
  have s2 : I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D (s'.den γ) q.1 :=
    hv' γ q hq D hD hqD
  have e := h γ D q.1 hqD (safeD_univD16 s1) (safeD_univD16 s2)
  exact ⟨e.1.shows, e.2.shows⟩

theorem proof_den_seq9BA {A : S.Ty} (c : CTm9BA T Γ ξ (.arr A) .reg) (r : CTm9BA T (A :: Γ) ξ.c l .reg)
    (γ : I.env Γ) :
    (CTm9BA.slet (.lam r) c).den γ = Tree.bind (c.den γ) fun a => r.den (γ, a) := by
  simp only [CTm9BA.den]

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeD16 T)

theorem proof_sat_ofPool9BA {Es : EffSemD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T} (hThr : PoolThreadLaws9BA T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, CLaw9BA 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidReg9BA L s P →
      CValidReg9BA L s' P → PoolEqAt9BA s s' P) :
    (EqSemD16.ofPool T hE hI hW1 hL hdag).Sat9BA Es 𝓔 Ax true := by
  refine (sat_ofPool_iff9BA hE hI hW1 hL hdag).2 ?_
  intro Γ ξ l L s s' P₁ hl hv hv'
  cases hl with
  | ax h => exact hIn (.ax h) hv hv'
  | observe _ _ h1 h2 => exact hIn (.observe _ _ h1 h2) hv hv'
  | observeDiscard _ _ => exact hIn (.observeDiscard _ _) hv hv'
  | discard _ h1 h2 => exact hIn (.discard _ h1 h2) hv hv'
  | duplicate _ h1 h2 => exact hIn (.duplicate _ h1 h2) hv hv'
  | commuteRo _ h1 h2 h3 h4 => exact hIn (.commuteRo _ h1 h2 h3 h4) hv hv'
  | forkJoin P Q c r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.forkJoin (P.at γ) (Q.at γ) (c.den γ) (r.den γ) (CTm9BA.den_childStops c γ)
    have e1 : (CTm9BA.fork P Q c (.join (.var .z) r.wk)).den γ =
        forkTD16 T (P.at γ) (Q.at γ) (c.den γ) fun a => joinTD16 T a (r.den γ) := by
      rw [CTm9BA.den_fork]
      congr 1
      congr 1
      funext a
      rw [CTm9BA.den_join, ModelD16.val_lg_z, T.tidN.nm_of, CTm9BA.den_wk]
    have e2 : (CTm9BA.slet (.lam (r.wk (A := .unit))) c).den γ =
        Tree.bind (c.den γ) fun _ => r.den γ := by
      rw [proof_den_seq9BA]
      congr 1
      funext a
      rw [CTm9BA.den_wk]
    rw [e1, e2]
    exact e
  | forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.forkFork (P₁.at γ) (Q₁.at γ) (P₂.at γ) (Q₂.at γ) (c₁.den γ) (c₂.den γ)
      fun a b => r.den ((γ, T.tidN.of a), T.tidN.of b)
    have e1 : (CTm9BA.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)).den γ =
        forkTD16 T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
          forkTD16 T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
            r.den ((γ, T.tidN.of a), T.tidN.of b) := by
      rw [CTm9BA.den_fork]
      congr 1
      congr 1
      funext a
      rw [CTm9BA.den_fork, CTm9BA.den_wk]
      rfl
    have e2 : (CTm9BA.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren MRen.swap9BA))).den γ =
        forkTD16 T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
          forkTD16 T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
            r.den ((γ, T.tidN.of a), T.tidN.of b) := by
      rw [CTm9BA.den_fork]
      congr 1
      congr 1
      funext b
      rw [CTm9BA.den_fork, CTm9BA.den_wk]
      show forkTD16 T (P₁.at γ) (Q₁.at γ) (c₁.den γ) _ = _
      congr 1
      funext a
      rw [CTm9BA.den_ren, ModelD16.renEnv_swap]
    rw [e1, e2]
    exact e
  | forkFirst P Q d r h1 hΦ hent h2 => exact hThr.forkFirst P Q d r h1 hΦ hent h2 hv hv'
  | forkPast P Q c r h1 h2 => exact hThr.forkPast P Q c r h1 h2 hv hv'
  | joinJoin v w r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.joinJoin (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm9BA.den_join] using e
  | detachFork v P Q c r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.detachFork (T.tidN.nm (I.val v.lg γ)) (P.at γ) (Q.at γ) (c.den γ)
      fun b => r.den (γ, T.tidN.of b)
    have e1 : (CTm9BA.detach v (.fork P Q c r)).den γ =
        detachTD16 T (T.tidN.nm (I.val v.lg γ))
          (forkTD16 T (P.at γ) (Q.at γ) (c.den γ) fun b => r.den (γ, T.tidN.of b)) := by
      rw [CTm9BA.den_detach, CTm9BA.den_fork]
    have e2 : (CTm9BA.fork P Q c (.detach v.wk r)).den γ =
        forkTD16 T (P.at γ) (Q.at γ) (c.den γ) fun b =>
          detachTD16 T (T.tidN.nm (I.val v.lg γ)) (r.den (γ, T.tidN.of b)) := by
      rw [CTm9BA.den_fork]
      congr 1
      congr 1
      funext b
      rw [CTm9BA.den_detach, ModelD16.val_lg_wk]
    rw [e1, e2]
    exact e
  | detachJoin v w r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.detachJoin (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm9BA.den_join, CTm9BA.den_detach] using e
  | detachDetach v w r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.detachDetach (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm9BA.den_detach] using e
  | detachNewlock v R r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.detachNewlock (T.tidN.nm (I.val v.lg γ)) (R.at γ)
      fun ℓ => r.den (γ, T.lckN.of ℓ)
    have e1 : (CTm9BA.detach v (.newlock R r)).den γ =
        detachTD16 T (T.tidN.nm (I.val v.lg γ))
          (newlockTD16 T (R.at γ) fun ℓ => r.den (γ, T.lckN.of ℓ)) := by
      rw [CTm9BA.den_detach, CTm9BA.den_newlock]
      rfl
    have e2 : (CTm9BA.newlock R (.detach v.wk r)).den γ =
        newlockTD16 T (R.at γ) fun ℓ =>
          detachTD16 T (T.tidN.nm (I.val v.lg γ)) (r.den (γ, T.lckN.of ℓ)) := by
      rw [CTm9BA.den_newlock]
      congr 1
      funext ℓ
      rw [CTm9BA.den_detach, ModelD16.val_lg_wk]
    rw [e1, e2]
    exact e
  | detachAcquire v w r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.detachAcquire (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm9BA.den_acquire, CTm9BA.den_detach] using e
  | detachRelease v w r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.detachRelease (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm9BA.den_release, CTm9BA.den_detach] using e
  | detachDestroy v w r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.detachDestroy (T.tidN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm9BA.den_destroy, CTm9BA.den_detach] using e
  | newlockDestroy R r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.newlockDestroy (R.at γ) (s'.den γ)
    have e1 : (CTm9BA.newlock R (.destroy (.var .z) s'.wk)).den γ =
        newlockTD16 T (R.at γ) fun ℓ => destroyTD16 T ℓ (s'.den γ) := by
      rw [CTm9BA.den_newlock]
      congr 1
      funext ℓ
      have hn : T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))) = ℓ := by
        rw [val_var_zD16]
        exact T.lckN.nm_of ℓ
      rw [CTm9BA.den_destroy, CTm9BA.den_wk]
      show destroyTD16 T (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))))
        (s'.den γ) = _
      rw [hn]
    rw [e1]
    exact e
  | acquireRelease R v r => exact hThr.acquireRelease R v _ hv hv'
  | acquireAcquire v w r =>
    refine proof_poolEqAt_of9BA hv hv' fun γ => ?_
    have e := hThr.acquireAcquire (T.lckN.nm (I.val v.lg γ)) (T.lckN.nm (I.val w.lg γ)) (r.den γ)
    simpa only [CTm9BA.den_acquire] using e

end Assembly

end Ref

end SSA
