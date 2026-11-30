module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Defs

/-! # Ranked comparison of canonical SC machines -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Lowered

open Silmaril.Semantics.Brookes.Divergence

/-- A store-uniform ranked weak simulation relating the two entries. -/
def Simulates {A : Type} (p q : Lowered A) : Prop :=
  ∃ sim : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine,
    ∃ rank, sim.relates rank p.entry q.entry

end Silmaril.Isotope.BrookesLetParIter.Divergence.Lowered

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open LetIter.ProofRelevant.Semantics

/-- Fill the old bound environment with the values of the substitution images,
in the same newest-first index order as the typed substitution. -/
abbrev pullValue {n : Nat} {β : BoundCtx SCType n}
    (v : (i : Fin n) → value (β.get i)) : BoundDen β :=
  LetParIter.envOf β v

end Silmaril.Isotope.BrookesLetParIter.Divergence
