module

public import Silmaril.Computability.Complexity.Effective

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock

example
    (effective : ∀ program clock,
      EffectiveBoundedDecider .exponential .binary program clock) :
    ClassSet.EXPTIME ⊆ ClassSet.COMPUTABLE :=
  exptime_subset_COMPUTABLE_of_effectiveBoundedDecider effective

example
    (effective : ∀ program clock,
      EffectiveBoundedDecider .exponential .binary program clock) :
    ClassSet.P ⊆ ClassSet.COMPUTABLE :=
  p_subset_COMPUTABLE_of_effectiveBoundedDecider effective

end Silmaril.Computability.Complexity
