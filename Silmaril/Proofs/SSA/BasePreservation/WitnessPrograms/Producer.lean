module

public import Silmaril.Proofs.SSA.BasePreservation.WitnessPrograms.Bind

/-! Close a witness-dependent representative before promoting it.
Freshness refers to the caller environment before binding the witness. -/

public section
namespace SSA.BasePreservation.WitnessPrograms.Proofs
open Ref SSA.Std BaseStructure Standard Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}
  {R : Assn (model N) Δ} {H : Assn (model N) (B :: Δ)} {Q : Assn (model N) (A :: Addr :: Γ)}
  {r : RTm (model N) Δ (.arr A) .reg} {t : RTm (model N) (B :: Δ) (.arr A) .reg}
  {J : LTyR (model N) (B :: Δ) (.arr A)} {ε η : Fx} (σ : Subst Γ Δ)

private theorem compare (h : Covers R H) (e : Proven (.eqReg J r.wk t H)) :
    Proven (.eqReg (.arr A .top .one) r (run R H t) R) := by
  cases J
  exact close h (.narrowEq e (.arr (fun _ _ _ => trivial) (Fx.one_le _)))

theorem promote (q : NoChoice Q) (ok : ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden Q ((model N).substEnv σ δ))
    (h : Covers R H)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) r R ε))
    (b : Proven (.reg .part (LTyR.arr A (freshExit (Q.substS σ.lift.lift)) .one).wk t H η))
    (e : Proven (.eqReg J r.wk t H)) :
    ∃ u, Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) u R ε) ∧
      Proven (.eqReg (.arr A ((freshExit Q).substS σ.lift) .one) r u R) :=
  Visibility.promote σ q ok d (typed h b) (compare h e)

variable {p : Parameters.Code N Γ}

theorem equation {v : RTm (model N) (B :: Δ) (.arr p.A) .reg} {K : LTyR (model N) (B :: Δ) (.arr p.A)}
    (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (subst (heapSubst N) p.typing σ)) (inc : (p.P.substS σ).Entails H.ex)
    (b : Proven (.reg .part (LTyR.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one).wk v H η))
    (e : Proven (.eqReg K (p.c.subst σ).wk v H)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  have h := exact_cover (R := p.P.substS σ) (fun _ => p.exactPre _) inc
  exact Visibility.equation σ ok d (typed h b) (compare h e)

theorem fresh {H : Assn (model N) (B :: Addr :: Γ)} {v : RTm (model N) (B :: Addr :: Γ) (.arr p.A) .reg}
    {K : LTyR (model N) (B :: Addr :: Γ) (.arr p.A)}
    (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (ProtectedNames.trial p)) (inc : (p.P.wk.and .fresh).Entails H.ex)
    (b : Proven (.reg .part (LTyR.arr p.A (freshExit (p.Q.substS (Subst.ofRen Ren.wk).lift.lift)) .one).wk v H η))
    (e : Proven (.eqReg K p.c.wk.wk v H)) : Proven (ProducerTest.fresh p) := by
  have h := exact_cover (R := p.P.wk.and .fresh) (fun δ _ i _ j => p.exactPre δ.1 i.1 j.1) inc
  exact Visibility.fresh ok d (typed h b) (compare h e)

end SSA.BasePreservation.WitnessPrograms.Proofs
