module

public import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Defs
public import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Defs
import all Silmaril.Languages.Starlark.Binary64.GeneralFormat.Defs

public section

namespace Silmaril.Languages.Starlark.Binary64

/-- A separate bridge to the exact selector keeps its rational API out of
clients that only need the general text rules. -/
theorem generalCandidate_eq (bits : UInt64) :
    generalCandidate bits = (shortestDecimal? bits).map (fun selected =>
      ⟨selected.negative, selected.number.coefficient, selected.number.exponent⟩) := by
  simp [generalCandidate]

end Silmaril.Languages.Starlark.Binary64
