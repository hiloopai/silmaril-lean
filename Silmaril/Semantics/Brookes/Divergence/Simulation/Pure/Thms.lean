module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Pure.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Pure.Return

/-! # A return adapter for pure shared-store machines -/

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v x

/-- A pure machine and the immediate return of its common reachable result
simulate each other from their entries, uniformly in the store. Every source
step is silent and decreases the supplied rank. Every active control can
progress silently. The common-result premise is required only for returns
reachable from the entry. -/
theorem Machine.WeakSimulation.pure_returning {Store : Type u} {A : Type v} {X : Type x}
    (p : Machine Store X A) (entry : X) (result : A) (rank : X → Nat)
    (silent_step : ∀ ⦃x label next⦄, p.Steps x label next →
      label = .silent ∧ rank next < rank x)
    (progress : ∀ x, (∃ a, p.inspect x = .inl a) ∨ ∃ next, p.Steps x .silent next)
    (common : ∀ ⦃x a⦄, p.SilentReachable entry x → p.inspect x = .inl a → a = result) :
    (∃ sim : Machine.WeakSimulation.{u,v,x,0,0} p (Machine.returning result),
      ∃ r, sim.relates r entry ()) ∧
    (∃ sim : Machine.WeakSimulation.{u,v,0,x,0} (Machine.returning result) p,
      ∃ r, sim.relates r () entry) :=
  Proofs.Semantics.Brookes.Divergence.Simulation.Pure.pure_returning
    p entry result rank silent_step progress common

end Silmaril.Semantics.Brookes.Divergence
