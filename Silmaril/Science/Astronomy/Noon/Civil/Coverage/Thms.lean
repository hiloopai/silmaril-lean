module

public import Silmaril.Science.Astronomy.Noon.Civil.Coverage.Defs
public import Silmaril.Numeric.TimeZone.Policy.Defs
import Silmaril.Proofs.Science.Astronomy.Noon.Coverage

/-! # Completeness and signed offsets for supplied zone policies -/

public section

namespace Silmaril.Science.Astronomy.Noon.Civil

open Silmaril.Science.Astronomy.Noon
open Silmaril.Numeric TimeZone

/-- Every candidate of the reference rules is covered and returned if the
    effective offset envelope puts the whole candidate window in support. -/
theorem referenceCandidates_complete {zone : NamedZone} {reference : Rules} {wall : WallTime}
    {lower upper : Int} (agreement : AgreesOnSupport zone reference)
    (bounded : reference.OffsetsWithin lower upper) (covers : CoversCandidateWindow zone wall lower upper) :
    (referenceCandidates zone reference wall).Complete :=
  Proofs.Science.Astronomy.Noon.Coverage.referenceCandidates_complete agreement bounded covers

/-- An empty covered result with a completeness witness certifies a gap in
    the supplied reference rules. -/
theorem referenceCandidates_gap_of_noSolution {zone : NamedZone} {reference : Rules} {wall : WallTime}
    (complete : (referenceCandidates zone reference wall).Complete) (empty : zone.resolveLocal wall = .noSolution) :
    (referenceCandidates zone reference wall).IsGap :=
  ⟨complete, by simp [referenceCandidates, candidateSet, empty, LocalResolution.candidates]⟩

/-- A policy candidate round-trips using the sum of its actual base and signed saving. -/
theorem mem_policyCandidates_iff (schedule : PolicySchedule) (wall : WallTime) (instant : UnixTime) :
    instant ∈ (schedule.namedZone.resolveLocal wall).candidates ↔
      ∃ policy, schedule.policyAt? instant = some policy ∧
        (Offset.ofSeconds policy.totalSeconds).toLocal instant = wall :=
  Proofs.Science.Astronomy.Noon.Coverage.mem_policyCandidates_iff schedule wall instant

/-- The reference offset envelope applies to the offset recovered from each
    projected policy candidate, in signed nanoseconds. -/
theorem policyCandidate_offset_bounds {schedule : PolicySchedule} {wall : WallTime}
    {instant : UnixTime} {lower upper : Int} (bounded : schedule.namedZone.rules.OffsetsWithin lower upper)
    (member : instant ∈ (schedule.namedZone.resolveLocal wall).candidates) :
    lower ≤ wall.ticks - instant.ticks ∧ wall.ticks - instant.ticks ≤ upper :=
  Proofs.Science.Astronomy.Noon.Coverage.policyCandidate_offset_bounds bounded member

end Silmaril.Science.Astronomy.Noon.Civil
