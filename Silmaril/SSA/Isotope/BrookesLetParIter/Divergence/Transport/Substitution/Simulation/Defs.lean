module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs

/-! # Ranked comparison of canonical SC machines -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Lowered

open Silmaril.Semantics.Brookes.Divergence

/-- A store-uniform ranked weak simulation relating the two entries. -/
def Simulates {A : Type} (p q : Lowered A) : Prop :=
  ∃ sim : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine,
    ∃ rank, sim.relates rank p.entry q.entry

/-- Both directions admit a store-uniform ranked weak simulation. -/
def MutuallySimulates {A : Type} (p q : Lowered A) : Prop :=
  p.Simulates q ∧ q.Simulates p

end Silmaril.Isotope.BrookesLetParIter.Divergence.Lowered
