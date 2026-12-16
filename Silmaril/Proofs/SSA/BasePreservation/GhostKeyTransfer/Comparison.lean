module

public import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Replay

/-! The exact input cannot contain an added key. The allocated witness
occurs as a key at the exit, so exclusion there proves its freshness. -/

public section
namespace SSA.BasePreservation.GhostKeyTransfer.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {m : Mode}
  {P : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)} {R : Assn (model N) Δ}
  {v : RTm (model N) Δ (.arr A) .reg} {ε δ : Fx} (σ : Subst Γ Δ)

theorem retype (hp : Footprints.Owned P) (hq : AllocationKeys.Allocated P Q) (h : R.Entails (P.substS σ))
    (d : Checked (vacant σ) (.reg m (.arr A ((freshExit Q).substS σ.lift) .one) v R ε)) :
    Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) .one) v R ε) := by
  have t := Der.frameReg (region (reservation σ) .here d) (Assn.emp.and (CallDomain.enabled (P.substS σ)))
  refine .conseq (.narrowReg t (.arr ?_ (Fx.le_refl _))) ?_
  · rintro ⟨γ, a⟩ w ⟨q, _, ⟨hw, hs⟩, ⟨rfl, en⟩, j⟩
    rw [join_func j (join_emp q)]
    change q ∈ (freshExit Q).sat ((model N).substEnv σ.lift (γ, a)) at hw
    rw [Model.substEnv_lift] at hw
    obtain ⟨y, hy, hx⟩ := (freshExit_iff _ a q).mp hw
    have key := hq _ en y a q hy hx
    refine (freshExit_iff γ a q).mpr ⟨y, fun i => Finset.disjoint_left.mp hs key (Finset.mem_sdiff.mpr ⟨i, hy⟩), ?_⟩
    change q ∈ Q.sat ((model N).substEnv σ.lift.lift ((γ, y), a))
    rwa [Model.substEnv_lift, Model.substEnv_lift]
  · intro γ w k
    refine ⟨w, emp, ⟨k, ?_⟩, ⟨rfl, w, h _ k⟩, join_emp w⟩
    exact Finset.disjoint_left.mpr fun _ i j => (Finset.mem_sdiff.mp j).2 (hp _ w (h _ k) (Heap.dom_subset_supp w i))

private theorem normalize {T : Assn (model N) Δ} {X : Assn (model N) (A :: Addr :: Δ)}
    (hp : HeapTypicality.Exact T) (hq : NoChoice X) (h : R.Entails T) (nb : ε.nb)
    (d : Proven (.reg .tot (.arr A (freshExit X) .one) v R ε)) :
    Proven (.eqReg (.arr A .top .one) v (RTm.specTm T X) R) := by
  have hr : HeapTypicality.Exact R := fun γ _ a _ b => hp γ (h γ a) (h γ b)
  have e := ProducerTest.normalize hr hq nb d
  have t := (Endpoints.region (fun _ _ _ _ k => k) e).2
  have hd (γ : (model N).env Δ) : ((T.wk (A := .unit)).fam γ).Determinate := by
    intro w a x b y u z i j hx hy
    obtain rfl := hp γ hx hy
    exact ⟨rfl, join_cancel i j⟩
  exact e.transReg (CallDomain.loosen (v := .unit) (X := T.wk) (V := R.wk)
    (fun γ => h γ.1) hd hr (fun _ w k => ⟨w, emp, k, trivial, join_emp w⟩) t).2

theorem comparison (hp : HeapTypicality.Exact P) (hq : NoChoice Q) (key : AllocationKeys.Allocated P Q)
    (h : R.Entails (P.substS σ)) (nb : ε.nb)
    (d : Checked (vacant σ) (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) v R ε)) :
    Proven (.eqReg (.arr A .top .one) v (RTm.specTm (P.substS σ) (Q.substS σ.lift.lift)) R) :=
  normalize (fun _ => hp _) (subst_noChoice hq σ) h nb (retype σ (Footprints.Owned.of_exact hp) key h d)

variable {p : Parameters.Code N Γ} {u : RTm (model N) Δ (.arr p.A) .reg} {K : LTyR (model N) Δ (.arr p.A)}

theorem donor (hq : AllocationKeys.Allocated p.P p.Q) (nb : ε.nb)
    (d : Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) (p.c.subst σ) (p.P.substS σ) δ))
    (e : Proven (.eqReg K (p.c.subst σ) u (p.P.substS σ)))
    (a : Checked (vacant σ) (.reg .part (.arr p.A ((freshExit p.Q).substS σ.lift) .one) u (p.P.substS σ) ε)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  have t := retype σ (Footprints.Owned.of_exact p.exactPre) hq (fun _ _ x => x) a
  have k := Der.eqEffectReg d (ChangeExits.region d t e) t
  rw [ProducerTest.specialized]
  exact ProducerTest.normalize (fun _ => p.exactPre _) (subst_noChoice p.uniquePost σ) nb k

theorem trial (hq : AllocationKeys.Allocated p.P p.Q)
    (d : Checked (vacant (Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr)))) (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) := by
  let τ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  let T := (p.P.wk (A := Addr)).and Assn.fresh
  have k : Checked (vacant τ) (.reg .tot (.arr p.A ((freshExit p.Q).substS τ.lift) .one) p.c.wk T Fx.nbOnly) := by
    have he := LTyR.substS_ofRen (Ren.wk (A := Addr)) (LTyR.arr p.A (freshExit p.Q) .one)
    rw [← LTyR.wk_eq_ren] at he
    simp only [csubst] at he
    rw [he]
    exact d
  have h : T.Entails (p.P.substS τ) := by
    rw [Assn.substS_ofRen, ← Assn.wk_eq_ren]
    exact fun _ _ a => a.1
  have a := comparison τ p.exactPre p.uniquePost hq h (ε := Fx.nbOnly) trivial k
  unfold ProducerTest.fresh
  rw [wk_eq_subst (RTm.specTm p.P p.Q)]
  simp only [RTm.subst, csubst, subst_skip, Tm.subst, Subst.lift, Tm.up_pure]
  exact a

end SSA.BasePreservation.GhostKeyTransfer.Proofs
