module

public import Silmaril.Proofs.SSA.HeapWeakening.Relay

/-! Adapt the unrestricted forwarding call of ProducerTest.normalize.
Replace on the restricted input first, then weaken the specification's
exhale. In particular, there is no need to extend a trial to aliases. -/

public section
namespace SSA.HeapWeakening.Proofs
open Ref SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence ObservationRelay SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {P R : Assn (model N) Δ} {Q : Assn (model N) (A :: Addr :: Δ)} {ε : Fx}
  {c : RTm (model N) Δ (.arr A) .reg} {p : Parameters.Code N Γ}

local notation "E" => HeapTypicality.effects N

private theorem identity {l : sig.LTy} {i : sig.CTy} (r : RTm (model N) Δ l i) : r.ssubst .stoup = r := by
  induction r <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem determinate (h : HeapTypicality.Exact P) (δ : (model N).env Δ) :
    ((P.wk (A := .unit)).fam δ).Determinate := by
  intro _ _ _ _ _ _ _ i j a b
  obtain rfl := h δ a b
  exact ⟨rfl, join_cancel i j⟩

private theorem spec (h : HeapTypicality.Exact P) :
    WithHeap (.reg .part (.arr A .top .one) (RTm.specTm P Q) (P.star .emp) Fx.none) := by
  refine .subEffectReg (.exhale (𝓔 := E) (ε := Fx.none) .unit (determinate h) ?_) (Fx.le_none _)
  refine .subEffectReg (.new (𝓔 := E) (ε := Fx.none) ?_) (Fx.le_none _)
  refine .subEffectReg (.inhale (𝓔 := E) (ε := Fx.one) ?_) (Fx.le_none _)
  exact .conseq (.app .stoup (.var .z) (Fx.le_refl _)) (fun _ _ _ => trivial)

private theorem normalize (hp : HeapTypicality.Exact P) (hq : NoChoice Q) (sub : R.Entails P)
    (d : WithHeap (.reg .tot (.arr A (freshExit Q) .one) c R Fx.nbOnly)) :
    WithHeap (.eqReg (.arr A .top .one) c (RTm.specTm P Q) R) := by
  let K := LTyR.arr (I := model N) (Γ := Δ) A .top Fx.one
  have t : WithHeap (.reg .part K c R Fx.nbOnly) :=
    .narrowReg (.forgetReg d) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  have eta : WithHeap (.lab .part K (.lam (RTm.exit (.var .z))) K) :=
    .lam (𝓔 := E) (ε := Fx.one) (.app .stoup (.var .z) (Fx.le_refl _))
  have e := Der.congSletReg (Der.arrEta (t := .stoup) eta .stoup) t.reflReg
  have b := Der.stoupBetaReg (Der.sletReg .stoup t) ((identity c).symm ▸ t)
  rw [identity] at b
  have hr : HeapTypicality.Exact R := fun δ _ a _ u => hp δ (sub δ a) (sub δ u)
  have x := spec (Q := Q) hr
  have f := Der.replace (F := .emp) (RTm.exit (.var .z)) d trivial hr hq (fun z => ⟨z, rfl⟩)
    ((star_emp R).symm ▸ eta.sletReg t) x
  have y : WithHeap (.reg .part K (RTm.specTm P Q) (R.star .emp) Fx.none) :=
    .conseq (spec hp) (by rw [star_emp, star_emp]; exact sub)
  have g : WithHeap (.eqReg K (RTm.specTm P Q) (RTm.specTm R Q) (R.star .emp)) :=
    .exhaleWeaken .unit _ (fun δ => sub δ.1) (determinate hp) y x
  rw [star_emp] at f g
  exact (e.transReg b).symmReg.transReg (f.transReg g.symmReg)

theorem compare (σ : Subst Γ Δ) (sub : R.Entails (p.P.substS σ))
    (h : ProtectedNames.Relayed true (relay true p.c) ∨
      ProtectedNames.Relayed false (relay true p.c) ∧ ε.nb ∧
        ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden p.Q ((model N).substEnv σ δ))
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) R ε)) :
    WithHeap (.eqReg (.arr p.A .top .one) (p.c.subst σ)
      (RTm.specTm (p.P.substS σ) (p.Q.substS σ.lift.lift)) R) := by
  have t := strong σ sub h d
  have e := (region_all congruence d).2
  exact .transReg (.narrowEq e (.arr (fun _ _ _ => trivial) (Fx.le_refl _)))
    (normalize (fun _ => p.exactPre _) (subst_noChoice p.uniquePost σ) sub t)

theorem equation (σ : Subst Γ Δ) (h : Ready p (relay true p.c))
    (d : WithHeap (subst (heapSubst N) p.typing σ)) :
    WithHeap (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  simp only [Parameters.Code.typing, subst, ctx, csubst] at d
  rw [ProducerTest.specialized]
  refine compare σ (fun _ _ k => k) ?_ d
  rcases h with a | ⟨a, v⟩
  · exact .inl a
  · exact .inr ⟨a, p.nb, fun _ k => v _ k⟩

theorem fresh (h : Ready p (relay true p.c)) (d : WithHeap (ProtectedNames.trial p)) :
    WithHeap (ProducerTest.fresh p) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  let U := (p.P.wk (A := Addr)).and .fresh
  have sub : U.Entails (p.P.substS σ) := by
    rw [Assn.substS_ofRen, ← Assn.wk_eq_ren]
    exact fun _ _ k => k.1
  have t : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one)
      (p.c.subst σ) U Fx.nbOnly) := by
    have a : WithHeap (.reg .tot ((LTyR.arr p.A (freshExit p.Q) .one).substS σ) (p.c.subst σ) U Fx.nbOnly) := by
      simpa only [σ, LTyR.substS_ofRen, ← LTyR.wk_eq_ren, ← wk_eq_subst, ProtectedNames.trial] using d
    simpa only [csubst] using a
  have e := compare σ sub (p := p) (ε := Fx.nbOnly) (h.imp_right fun ⟨a, v⟩ =>
    ⟨a, trivial, fun δ ⟨w, hw⟩ => v _ ⟨w, sub δ hw⟩⟩) t
  have eq : (RTm.specTm p.P p.Q).subst σ = RTm.specTm (p.P.substS σ) (p.Q.substS σ.lift.lift) := by
    simp only [RTm.specTm, RTm.exit, RTm.subst, csubst, subst_skip, Tm.subst, Subst.lift, Tm.up_pure]
  rw [← eq] at e
  simpa only [ProducerTest.fresh, σ, ← wk_eq_subst] using e

end SSA.HeapWeakening.Proofs
