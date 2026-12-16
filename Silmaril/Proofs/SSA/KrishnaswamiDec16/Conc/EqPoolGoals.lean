module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolGoals.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolGoals.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

theorem proof_poolEqAt_ofD16 {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P)
    (h : ∀ γ, PoolEqTD16 T (s.den γ) (s'.den γ)) : PoolEqAtD16 s s' P := fun γ q hq D hD hqD => by
  have s1 : I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D (s.den γ) q.1 :=
    hv γ q hq D hD hqD
  have s2 : I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D (s'.den γ) q.1 :=
    hv' γ q hq D hD hqD
  have e := h γ D q.1 hqD (safeD_univD16 s1) (safeD_univD16 s2)
  exact ⟨e.1.shows, e.2.shows⟩

theorem proof_val_wk'D16 {A B : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) (b : I.ty B) :
    I.val (v.wk (B := B)) ((γ, b) : I.env (B :: Γ)) = I.val v γ := by
  rw [ModelD16.val_ren, ModelD16.renEnv_wk]

theorem proof_den_seqD16 {A : S.Ty} (c : CTmD16 T Γ (.arr A) .reg) (r : CTmD16 T (A :: Γ) l .reg)
    (γ : I.env Γ) :
    (CTmD16.slet (.lam r) c).den γ = Tree.bind (c.den γ) fun a => r.den (γ, a) := by
  simp only [CTmD16.den]

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeD16 T)

theorem proof_sat_ofPoolD16 {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} (hThr : PoolThreadLawsD16 T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, CLawD16 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidRegD16 L s P →
      CValidRegD16 L s' P → PoolEqAtD16 s s' P) :
    (EqSemD16.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax true := by
  refine (sat_ofPool_iffD16 hE hI hW1 hL hdag).2 ?_
  intro Γ l L s s' P₁ hl hv hv'
  cases hl with
  | ax h => exact hIn (.ax h) hv hv'
  | observe _ _ h1 h2 => exact hIn (.observe _ _ h1 h2) hv hv'
  | observeDiscard _ _ => exact hIn (.observeDiscard _ _) hv hv'
  | discard _ h1 h2 => exact hIn (.discard _ h1 h2) hv hv'
  | duplicate _ h1 h2 => exact hIn (.duplicate _ h1 h2) hv hv'
  | commuteRo _ h1 h2 h3 h4 => exact hIn (.commuteRo _ h1 h2 h3 h4) hv hv'
  | forkJoin P Q c r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.forkJoin (P.at γ) (Q.at γ) (c.den γ) (r.den γ) (CTmD16.den_childStops c γ)
    have e1 : (CTmD16.fork P Q c (.join (.var .z) r.wk)).den γ =
        forkTD16 T (P.at γ) (Q.at γ) (c.den γ) fun a => joinTD16 T a (r.den γ) := by
      rw [CTmD16.den_fork]
      congr 1
      congr 1
      funext a
      rw [CTmD16.den_join, val_var_zD16, T.tidN.nm_of, CTmD16.den_wk]
    have e2 : (CTmD16.slet (.lam (r.wk (A := .unit))) c).den γ =
        Tree.bind (c.den γ) fun _ => r.den γ := by
      rw [proof_den_seqD16]
      congr 1
      funext a
      rw [CTmD16.den_wk]
    rw [e1, e2]
    exact e
  | forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.forkFork (P₁.at γ) (Q₁.at γ) (P₂.at γ) (Q₂.at γ) (c₁.den γ) (c₂.den γ)
      fun a b => r.den ((γ, T.tidN.of a), T.tidN.of b)
    have e1 : (CTmD16.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)).den γ =
        forkTD16 T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
          forkTD16 T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
            r.den ((γ, T.tidN.of a), T.tidN.of b) := by
      rw [CTmD16.den_fork]
      congr 1
      congr 1
      funext a
      rw [CTmD16.den_fork, CTmD16.den_wk]
      rfl
    have e2 : (CTmD16.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))).den γ =
        forkTD16 T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
          forkTD16 T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
            r.den ((γ, T.tidN.of a), T.tidN.of b) := by
      rw [CTmD16.den_fork]
      congr 1
      congr 1
      funext b
      rw [CTmD16.den_fork, CTmD16.den_wk]
      show forkTD16 T (P₁.at γ) (Q₁.at γ) (c₁.den γ) _ = _
      congr 1
      funext a
      rw [CTmD16.den_ren, ModelD16.renEnv_swap]
    rw [e1, e2]
    exact e
  | forkFirst P Q d r h1 hΦ hent h2 => exact hThr.forkFirst P Q d r h1 hΦ hent h2 hv hv'
  | forkPast P Q c r h1 h2 => exact hThr.forkPast P Q c r h1 h2 hv hv'
  | joinJoin v w r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.joinJoin (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTmD16.den_join] using e
  | detachFork v P Q c r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.detachFork (T.tidN.nm (I.val v γ)) (P.at γ) (Q.at γ) (c.den γ)
      fun b => r.den (γ, T.tidN.of b)
    have e1 : (CTmD16.detach v (.fork P Q c r)).den γ =
        detachTD16 T (T.tidN.nm (I.val v γ))
          (forkTD16 T (P.at γ) (Q.at γ) (c.den γ) fun b => r.den (γ, T.tidN.of b)) := by
      rw [CTmD16.den_detach, CTmD16.den_fork]
    have e2 : (CTmD16.fork P Q c (.detach v.wk r)).den γ =
        forkTD16 T (P.at γ) (Q.at γ) (c.den γ) fun b =>
          detachTD16 T (T.tidN.nm (I.val v γ)) (r.den (γ, T.tidN.of b)) := by
      rw [CTmD16.den_fork]
      congr 1
      congr 1
      funext b
      rw [CTmD16.den_detach, proof_val_wk'D16]
    rw [e1, e2]
    exact e
  | detachJoin v w r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.detachJoin (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTmD16.den_join, CTmD16.den_detach] using e
  | detachDetach v w r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.detachDetach (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTmD16.den_detach] using e
  | detachNewlock v R r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.detachNewlock (T.tidN.nm (I.val v γ)) (R.at γ)
      fun ℓ => r.den (γ, T.lckN.of ℓ)
    have e1 : (CTmD16.detach v (.newlock R r)).den γ =
        detachTD16 T (T.tidN.nm (I.val v γ))
          (newlockTD16 T (R.at γ) fun ℓ => r.den (γ, T.lckN.of ℓ)) := by
      rw [CTmD16.den_detach, CTmD16.den_newlock]
      rfl
    have e2 : (CTmD16.newlock R (.detach v.wk r)).den γ =
        newlockTD16 T (R.at γ) fun ℓ =>
          detachTD16 T (T.tidN.nm (I.val v γ)) (r.den (γ, T.lckN.of ℓ)) := by
      rw [CTmD16.den_newlock]
      congr 1
      funext ℓ
      rw [CTmD16.den_detach, proof_val_wk'D16]
    rw [e1, e2]
    exact e
  | detachAcquire v w r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.detachAcquire (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTmD16.den_acquire, CTmD16.den_detach] using e
  | detachRelease v w r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.detachRelease (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTmD16.den_release, CTmD16.den_detach] using e
  | detachDestroy v w r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.detachDestroy (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTmD16.den_destroy, CTmD16.den_detach] using e
  | newlockDestroy R r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.newlockDestroy (R.at γ) (s'.den γ)
    have e1 : (CTmD16.newlock R (.destroy (.var .z) s'.wk)).den γ =
        newlockTD16 T (R.at γ) fun ℓ => destroyTD16 T ℓ (s'.den γ) := by
      rw [CTmD16.den_newlock]
      congr 1
      funext ℓ
      have hn : T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))) = ℓ := by
        rw [val_var_zD16]
        exact T.lckN.nm_of ℓ
      rw [CTmD16.den_destroy, CTmD16.den_wk]
      show destroyTD16 T (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))))
        (s'.den γ) = _
      rw [hn]
    rw [e1]
    exact e
  | acquireRelease R v r => exact hThr.acquireRelease R v _ hv hv'
  | acquireAcquire v w r =>
    refine proof_poolEqAt_ofD16 hv hv' fun γ => ?_
    have e := hThr.acquireAcquire (T.lckN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTmD16.den_acquire] using e

end Assembly

end Ref

end SSA
