module

public import Silmaril.Formats.Sqlite.Vacuum.Defs
import Silmaril.Proofs.Formats.Sqlite.Vacuum.Observation

@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

/-- The executable `VACUUM INTO` core returns bytes only after re-decoding the
rebuilt image and checking the supported logical observation is unchanged. -/
theorem compactInto_verified {source : Bytes} {opt : Options} {result : Result}
    (_h : compactInto source opt = .ok result) :
    result.outputObservation = result.sourceObservation := by
  exact result.verified

/-- Success relates the actual byte strings at the shared decoding boundary. -/
theorem compactInto_roundTrip {source : Bytes} {opt : Options} {result : Result}
    (h : compactInto source opt = .ok result) :
    ∃ input output, decodeSupported source = .ok input ∧
      decodeSupported result.bytes = .ok output ∧ output.observation = input.observation :=
  Silmaril.Proofs.Formats.Sqlite.Vacuum.compactInto_roundTrip h

end Silmaril.Formats.Sqlite.Vacuum
