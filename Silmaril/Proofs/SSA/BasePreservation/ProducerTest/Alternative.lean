module

public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Caller

/-! Compare with a different implementation. The comparison need not
come from a syntactic edit of the original code. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {p : Code N Γ}

theorem alternative (σ : Subst Γ Δ) {v : RTm (model N) Δ (.arr p.A) .reg}
    {K : LTyR (model N) Δ (.arr p.A)} {ε : Fx} (hn : ε.nb)
    (d : Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) v (p.P.substS σ) ε))
    (e : Proven (.eqReg K (p.c.subst σ) v (p.P.substS σ))) : Proven (subst (heapSubst N) (equation p) σ) := by
  rw [specialized]
  exact .transReg (.narrowEq e (allow K))
    (normalize (fun _ => p.exactPre _) (subst_noChoice p.uniquePost σ) hn d)

theorem certified {v : RTm (model N) Γ (.arr p.A) .reg} {K : LTyR (model N) Γ (.arr p.A)}
    (h : Producer p.Q v p.P) (e : WithProducers (.eqReg K p.c v p.P)) (σ : Subst Γ Δ) :
    Proven (subst (heapSubst N) (equation p) σ) := by
  obtain ⟨_, hn, d⟩ := producer_exit σ p.exactPre h
  exact alternative σ hn d (producer_subst e σ)

theorem observed (σ : Subst [] Γ) : Proven (subst (heapSubst N) (equation (Coarse.code N)) σ) :=
  certified (p := Coarse.code N) Coarse.certificate (of_noReplace Coarse.compare) σ

end SSA.BasePreservation.ProducerTest.Proofs
