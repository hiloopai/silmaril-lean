module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Visibility.Adapter

/-! Use the total adapter on the original term. At the restricted exit
its composition with a merely partial representative equals that
representative. Recover the old effects by equality and separation. -/

public section
namespace SSA.BasePreservation.Visibility.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape CallDomain

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {Q : Assn (model N) (A :: Addr :: Γ)} {U : Assn (model N) (A :: Δ)} {R : Assn (model N) Δ}
  {r t : RTm (model N) Δ (.arr A) .reg} {J : LTyR (model N) Δ (.arr A)} {ε η : Fx} {m : Mode}

private theorem identity {l : sig.LTy} {i : sig.CTy} (u : RTm (model N) Δ l i) : u.ssubst .stoup = u := by
  induction u <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem prepare (d : Proven (.reg m (.arr A U .one) r R ε)) :
    Proven (.reg m (.arr A (U.and (enabled R).wk) .none) r R Fx.none) := by
  have f := (d.thenReg Fx.none).frameReg (Assn.emp.and (enabled R))
  refine .subEffectReg (.conseq (.narrowReg f (.arr ?_ ⟨And.right, And.right, And.right⟩)) ?_) (Fx.le_none _)
  · rintro ⟨δ, a⟩ w ⟨v, _, hv, ⟨rfl, en⟩, j⟩
    rw [join_func j (join_emp v)]
    exact ⟨hv, en⟩
  · exact fun _ w k => ⟨w, emp, k, ⟨rfl, ⟨w, k⟩⟩, join_emp w⟩

variable (σ : Subst Γ Δ)

theorem promote (q : NoChoice Q)
    (ok : ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden Q ((model N).substEnv σ δ))
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) r R ε))
    (b : Proven (.reg .part (.arr A (freshExit (Q.substS σ.lift.lift)) .one) t R η))
    (e : Proven (.eqReg J r t R)) :
    ∃ u, Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) u R ε) ∧
      Proven (.eqReg (.arr A ((freshExit Q).substS σ.lift) .one) r u R) := by
  let L := LTyR.arr A ((freshExit Q).substS σ.lift) .one
  let K := LTyR.arr A (freshExit (Q.substS σ.lift.lift)) .one
  have sub : SubD L K := .arr (target_subset σ) (Fx.le_refl _)
  obtain ⟨s, hs, cmp⟩ := adapter σ q ok
  have dr := Der.sletReg hs (prepare d)
  have dt := Der.sletReg hs.forgetLab (prepare (b.narrowReg sub))
  have idt := Der.stoupBetaReg (Der.sletReg .stoup b) ((identity t).symm ▸ b)
  rw [identity] at idt
  have eq := (ProducerTest.bind dr dt e).transReg ((Der.congSletReg cmp b.reflReg).transReg idt)
  have broad := (ChangeExits.region d (b.narrowReg sub) e).transReg (eq.narrowEq sub).symmReg
  have old := Der.eqEffectReg (dr.narrowReg sub) broad.symmReg d.forgetReg
  exact ⟨_, IsolatedCell.recover σ (fun δ k => (IsolatedCell.detects_iff σ δ q).mpr (.inr (ok δ k))) dr old, broad⟩

variable {p : Parameters.Code N Γ} {v : RTm (model N) Δ (.arr p.A) .reg} {K : LTyR (model N) Δ (.arr p.A)}

theorem equation (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (subst (heapSubst N) p.typing σ))
    (b : Proven (.reg .part (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) v (p.P.substS σ) η))
    (e : Proven (.eqReg K (p.c.subst σ) v (p.P.substS σ))) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  simp only [Parameters.Code.typing, subst, ctx, csubst] at d
  obtain ⟨_, h, k⟩ := promote σ p.uniquePost (fun δ en => ok _ en) d b e
  exact ProducerTest.alternative σ p.nb h k

private theorem restore {P : Assn (model N) Δ} {T : Assn (model N) (A :: Addr :: Δ)}
    (h : R.Entails P) (hp : HeapTypicality.Exact P)
    (e : Proven (.eqReg (.arr A .top .one) r (RTm.specTm R T) R)) :
    Proven (.eqReg (.arr A .top .one) r (RTm.specTm P T) R) := by
  have d := (Endpoints.region (fun _ _ _ _ k => k) e).2
  have hd (δ : (model N).env Δ) : ((P.wk (A := .unit)).fam δ).Determinate := by
    intro w a x b y u v i j hx hy
    obtain rfl := hp δ hx hy
    exact ⟨rfl, join_cancel i j⟩
  exact e.transReg (loosen (v := .unit) (X := P.wk) (V := R.wk) (fun δ => h δ.1) hd
    (fun δ _ x _ y => hp δ (h δ x) (h δ y)) (fun _ w k => ⟨w, emp, k, trivial, join_emp w⟩) d).2

variable {v : RTm (model N) (Addr :: Γ) (.arr p.A) .reg} {K : LTyR (model N) (Addr :: Γ) (.arr p.A)}

theorem fresh (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (ProtectedNames.trial p))
    (b : Proven (.reg .part (.arr p.A (freshExit (p.Q.substS (Subst.ofRen Ren.wk).lift.lift)) .one)
      v (p.P.wk.and .fresh) η))
    (e : Proven (.eqReg K p.c.wk v (p.P.wk.and .fresh))) : Proven (ProducerTest.fresh p) := by
  let τ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  let R := (p.P.wk (A := Addr)).and .fresh
  let T := p.Q.substS τ.lift.lift
  have le : R.Entails (p.P.substS τ) := by
    rintro ⟨γ, y⟩ w h
    change w ∈ p.P.sat ((model N).substEnv τ (γ, y))
    rw [Model.substEnv_ofRen, Model.renEnv_wk]
    exact h.1
  have h : Proven (.reg .tot (.arr p.A ((freshExit p.Q).substS τ.lift) .one) p.c.wk R Fx.nbOnly) := by
    have k := ProtectedNames.trial_iff.mp d
    rw [← wk_subst] at k
    simp only [subst, ctx, csubst, ← wk_eq_subst] at k
    exact .conseq k le
  have hp : HeapTypicality.Exact (p.P.substS τ) := fun _ => p.exactPre _
  obtain ⟨u, hu, eu⟩ := promote τ p.uniquePost (fun δ ⟨w, hw⟩ => ok _ ⟨w, le δ hw⟩) h b e
  have ref := ProducerTest.normalize (P := R) (Q := T)
    (fun δ _ i _ j => hp δ (le δ i) (le δ j)) (subst_noChoice p.uniquePost τ) trivial hu
  have eq := restore le hp ((eu.narrowEq (.arr (fun _ _ _ => trivial) (Fx.le_refl _))).transReg ref)
  have syn : (RTm.specTm p.P p.Q).wk = RTm.specTm (p.P.substS τ) T := by
    rw [wk_eq_subst]
    simp only [τ, T, RTm.specTm, RTm.exit, RTm.subst, csubst, subst_skip, Tm.subst, Subst.lift, Tm.up_pure]
  unfold ProducerTest.fresh
  rw [syn]
  exact eq

end SSA.BasePreservation.Visibility.Proofs
