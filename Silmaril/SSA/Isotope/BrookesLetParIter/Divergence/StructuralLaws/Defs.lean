module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs

/-! # Open machine comparisons for structural equations -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Semantics.Brookes.Divergence

/-- The two lowered entries are related by ranked weak simulations in both
directions. Their step and return obligations are uniform over stores. -/
def Lowered.MutuallySimulates {A : Type} (p q : Lowered A) : Prop :=
  (∃ sim : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine,
    ∃ rank, sim.relates rank p.entry q.entry) ∧
  (∃ sim : Machine.WeakSimulation.{0, 0, 0, 0, 0} q.machine p.machine,
    ∃ rank, sim.relates rank q.entry p.entry)

end Silmaril.Isotope.BrookesLetParIter.Divergence
