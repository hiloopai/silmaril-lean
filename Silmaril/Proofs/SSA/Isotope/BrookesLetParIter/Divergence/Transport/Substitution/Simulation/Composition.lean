module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation

open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

namespace Simulates

theorem observationsLE {A : Type} {p q : Lowered A} (h : p.Simulates q) :
    p.machine.ObservationsLE p.entry q.machine q.entry :=
  let ⟨sim, _, related⟩ := h; sim.observationsLE related

end Simulates

namespace MutuallySimulates

export Lowered.MutuallySimulates (refl symm trans bind parallel)

theorem iterate {A B : Type} {p q : Lowered A} {l r : A → Lowered (B ⊕ A)}
    (h : p.MutuallySimulates q) (entries : ∀ a, (l a).MutuallySimulates (r a)) :
    (p.iterateMachines l).MutuallySimulates (q.iterateMachines r) :=
  h.iterateMachines entries

end MutuallySimulates

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation
