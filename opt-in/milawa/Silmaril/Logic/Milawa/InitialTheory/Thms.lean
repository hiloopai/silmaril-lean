module

public import Silmaril.Logic.Milawa.InitialTheory.Defs
import Silmaril.Proofs.Logic.Milawa.InitialTheory.Validity

public section

namespace Silmaril.Milawa.InitialTheory

/-- Every pinned seed clause is valid under the object interpretation, for arbitrary
assignments to calls outside the seed signatures. -/
theorem context_valid (fallback : Interpretation) : context.Valid (interpretation fallback) :=
  Proofs.context_valid fallback

/-- The same interpretation supports the closed primitive evaluation rule. -/
theorem base_compatible (fallback : Interpretation) : (interpretation fallback).BaseCompatible :=
  ordinalInterpretation_preservesBase (baseInterpretation_compatible _)

/-- The same interpretation supports induction over its recognized ordinal values. -/
theorem ordinal_compatible (fallback : Interpretation) :
    (interpretation fallback).OrdinalCompatible :=
  ordinalInterpretation_compatible _

end Silmaril.Milawa.InitialTheory
