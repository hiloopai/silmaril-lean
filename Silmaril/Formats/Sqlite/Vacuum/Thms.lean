module

public import Silmaril.Formats.Sqlite.Vacuum.Defs

@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

/-- The executable `VACUUM INTO` core returns bytes only after re-decoding the
rebuilt image and checking the supported logical observation is unchanged. -/
theorem compactInto_verified {source : Bytes} {result : Result}
    (_h : compactInto source = .ok result) :
    result.outputObservation = result.sourceObservation := by
  exact result.verified

end Silmaril.Formats.Sqlite.Vacuum
