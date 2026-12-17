module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision 09a15d4ccecb905ab16935211bb858940ddeeda6.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace PoolLawProofs

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem poolEqAtRuns_of {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P)
    (h : ∀ γ, PoolEqTRuns T (s.den γ) (s'.den γ)) : PoolEqAtRuns s s' P :=
  fun γ q hq D hD hqD =>
    h γ D q.1 hqD (validRuns_any (hv γ q hq D hD hqD)) (validRuns_any (hv' γ q hq D hD hqD))

section Pool

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

theorem ceqRegRuns_pool_iff {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧ PoolEqAtRuns r r' P := by
  constructor
  · intro h
    exact ⟨h.left, h.right, fun γ q hq D hD hqD => (h γ q hq D hD hqD).2.2⟩
  · rintro ⟨h, h', hp⟩ γ q hq D hD hqD
    have s := CEqRegRuns.refl (E := EqSemRuns.pool T hE hI hW1 hL) hW1 h γ q hq D hD hqD
    have s' := CEqRegRuns.refl (E := EqSemRuns.pool T hE hI hW1 hL) hW1 h' γ q hq D hD hqD
    exact ⟨s.1, s'.1, hp γ q hq D hD hqD⟩

theorem satOrder_pool_iff {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    (EqSemRuns.pool T hE hI hW1 hL).SatOrder 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        SSA.RunOrder.Ref.CLaw 𝓔 Ax (fun j => j.ValidOrder) b L r r' P → (scRuns T).ValidReg L r P →
        (scRuns T).ValidReg L r' P → PoolEqAtRuns r r' P := by
  constructor
  · intro h Γ ξ l L r r' P hl hv hv'
    exact ((ceqRegRuns_pool_iff hE hI hW1 hL).1 (h hl hv hv')).2.2
  · intro h Γ ξ l L r r' P hl hv hv'
    exact (ceqRegRuns_pool_iff hE hI hW1 hL).2 ⟨hv, hv', h hl hv hv'⟩

end Pool

/-! ## The eleven laws of threads and locks that are proved with their premises on runs -/

section Thread

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

theorem poolLawRuns_newlockDestroy {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqTRuns T (newlockT T R fun ℓ => destroyT T ℓ r) r := fun _ _ _ hs hs' =>
  SSA.SC.Pool.EquivR.newlock_destroy_runs hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

theorem poolLawRuns_acquireRelease {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ}
    {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : (scRuns T).ValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : (scRuns T).ValidReg L r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)) :
    PoolEqAtRuns (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) :=
  fun γ q hq D hD hqD => by
    have s1 := validRuns_any (hv γ q hq D hD hqD)
    have s2 := validRuns_any (hv' γ q hq D hD hqD)
    rw [CTm.den_acquire, CTm.den_release] at s1 ⊢
    obtain ⟨p₀, hfull⟩ := lock_full R v hq
    exact SSA.SC.Pool.EquivR.acquire_release_runs hW1 (Model.mt_equivariant hE) T.sem_smul hfull s1 s2

theorem poolLawRuns_joinJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (joinT T a (joinT T b r)) (joinT T b (joinT T a r)) :=
  fun _ _ _ hs hs' =>
    SSA.SC.Pool.EquivR.join_join_runs hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

theorem poolLawRuns_detachJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (joinT T b r)) (joinT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => SSA.SC.Pool.EquivR.detach_past_runs (k := .join) hW1 (Model.mt_equivariant hE)
    T.sem_smul (by simp) (by simp) hs hs'

theorem poolLawRuns_detachDetach {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (detachT T b r)) (detachT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => SSA.SC.Pool.EquivR.detach_past_runs (k := .detach) hW1 (Model.mt_equivariant hE)
    T.sem_smul (by simp) (by simp) hs hs'

theorem poolLawRuns_detachNewlock {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqTRuns T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ)) :=
  fun _ _ _ hs hs' => SSA.SC.Pool.EquivR.detach_past_runs (k := .newlock) hW1 (Model.mt_equivariant hE)
    T.sem_smul (by simp) (by simp) hs hs'

theorem poolLawRuns_detachAcquire {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => SSA.SC.Pool.EquivR.detach_past_runs (k := .acquire) hW1 (Model.mt_equivariant hE)
    T.sem_smul (by simp) (by simp) hs hs'

theorem poolLawRuns_detachRelease {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => SSA.SC.Pool.EquivR.detach_past_runs (k := .release) hW1 (Model.mt_equivariant hE)
    T.sem_smul (by simp) (by simp) hs hs'

theorem poolLawRuns_detachDestroy {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => SSA.SC.Pool.EquivR.detach_past_runs (k := .destroy) hW1 (Model.mt_equivariant hE)
    T.sem_smul (by simp) (by simp) hs hs'

theorem poolLawRuns_detachFork {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml)
    (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqTRuns T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b)) :=
  fun _ _ _ hs hs' =>
    SSA.SC.Pool.EquivR.detach_fork_runs hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

theorem poolLawRuns_forkFork {X Z₁ Z₂ : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂]
    (P₁ Q₁ P₂ Q₂ : T.Fml) (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqTRuns T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b) :=
  fun _ _ _ hs hs' =>
    SSA.SC.Pool.EquivR.fork_fork_runs hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

theorem poolThreadLawsRuns {𝓔 : CEffAlg T} (hF : PoolForkLawsRuns T 𝓔) :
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

/-! ## The bridge at a region, on runs, and `observe` -/

theorem AgreeAtAll.poolEqAtRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : AgreeAtAll s s' P)
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P) :
    PoolEqAtRuns s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have v1 := validRuns_any (hv γ q hq D hD hqD)
  have v2 := validRuns_any (hv' γ q hq D hD hqD)
  rw [e] at v1 ⊢
  rw [e'] at v2 ⊢
  have hp1 : supp q.1.1 ⊆ D :=
    (show supp q.1.1 ⊆ supp q.1 from
      supp_prod (𝔸 := 𝔸) q.1.1 q.1.2 ▸ Finset.subset_union_left).trans hqD
  have hd : FunSupports (↑D : Set 𝔸)
      (fun x : X => (Tree.ret (.inl x) : Tree I.sig.R (Tree.End 𝔸 T.Fml I.sig X))) :=
    fun π _ x => Tree.smul_ret π _
  have hsa := Tree.supports_cut (Tree.thrF_supports (Fml := T.Fml) ha)
  have hsa' := Tree.supports_cut (Tree.thrF_supports (Fml := T.Fml) ha')
  rw [Tree.cut_thrF] at hsa hsa'
  have hcut : I.Mt.AgreeNom D (Tree.cut (Tree.bind (Tree.thrF a) k))
      (Tree.cut (Tree.bind (Tree.thrF a') k)) q.1.1 := by
    rw [Tree.cut_bind (Tree.thrF_supports ha), Tree.cut_bind (Tree.thrF_supports ha'),
      Tree.cut_thrF, Tree.cut_thrF]
    exact Machine.AgreeNom.bind (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 hsa hsa'
      hp1 (Tree.funSupports_cutThen hk) (Tree.funSupports_cutThen hk)
      (Machine.AgreeNom.bind (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 ha ha' hp1
        hd hd hag fun x h' _ => Machine.AgreeNom.refl _ _ _)
      fun x h' _ => Machine.AgreeNom.refl _ _ _
  exact Pool.EquivR.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
    (Model.mt_not_blocked hnb) v1 v2 hcut

theorem agreeAtAll_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAtAll (.observe A P r) (r.gsubst₁ e) R := by
  refine fun γ q hq D hD hqD => ?_
  have hne : ((R).sat γ).Nonempty := ⟨q, hq⟩
  refine ⟨I.ty A, inferInstance, I.observe A (P.fam γ), Tree.ret (I.val e γ),
    fun a => r.den (γ, a),
    den_observe P r γ, ?_, (supports_observe P γ).mono (Finset.coe_subset.2 hD),
    Machine.supports_ret_of_supp ((supp_val (I := I.toInterpretation) e γ).trans hD),
    (r.funSupports_body γ).mono (Finset.coe_subset.2 hD), ?_⟩
  · rw [CTm.den_gsubst₁, Tree.thrF_ret, Tree.ret_bind]
  · exact Machine.agreeNom_observeD16 hW1 (hf γ hne) (state_mem_star (P := P.subst e) (hR γ hq)) D

theorem poolRoLawsOrder {𝓔 : CEffAlg T} (hEnd : RoEndsTot T 𝓔) (h : PoolRoLawsTrees T) :
    PoolRoLawsOrder T 𝓔 where
  discard {Γ ξ l L A P Q c ε₀} r hd hro hv hv' := fun γ q hq D hD hqD => by
    have s1 := validRuns_any (hv γ q hq D hD hqD)
    have s2 := validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_wk] at s1 ⊢
    by_cases hs : Pool.HasStart I.sig (I.lab l) T.sem D q.1
    · exact h.discard hqD ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
        (hEnd hd hro γ q hq D hD hqD _ hs) s1 s2
    · exact ⟨Pool.LeR.of_not_hasStart hs s1.sup s2.sup, Pool.LeR.of_not_hasStart hs s2.sup s1.sup⟩
  duplicate {Γ ξ l L A P Q c ε₀} r hd hro hv hv' := fun γ q hq D hD hqD => by
    have s1 := validRuns_any (hv γ q hq D hD hqD)
    have s2 := validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_seq] at s1 ⊢
    rw [den_seq_diag] at s2 ⊢
    exact h.duplicate (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ))) hqD
      ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hd.2 .ro (𝓔.has_fx.2 hro) γ q hq D hD hqD).2 s1 s2
  commuteRo {Γ ξ l L A B P Q₁ Q₂ c₁ c₂ ε₁ ε₂} r hd₁ hro₁ hd₂ hro₂ hv hv' :=
    fun γ q hq D hD hqD => by
    have s1 := validRuns_any (hv γ q hq D hD hqD)
    have s2 := validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_seq] at s1 ⊢
    rw [den_seq_seq_swap] at s2 ⊢
    exact h.commuteRo (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ))) hqD
      ((CTm.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
      ((CTm.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hd₁.2 .ro (𝓔.has_fx.2 hro₁) γ q hq D hD hqD).2
      (hd₂.2 .ro (𝓔.has_fx.2 hro₂) γ q hq D hD hqD).2 s1 s2

/-! ## The assembly -/

theorem poolEqAtRuns_ofLaws {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : SSA.RunOrder.Ref.CLaw 𝓔 Ax (fun j => j.ValidOrder) b L s s' P₁)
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

end PoolLawProofs

end SSA.Designated.Ref
