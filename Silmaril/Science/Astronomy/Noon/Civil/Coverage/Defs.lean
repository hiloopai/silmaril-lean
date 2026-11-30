module

public import Silmaril.Science.Astronomy.Noon.Civil.Defs

/-! # Coverage relative to supplied time-zone rules -/

@[expose] public section

namespace Silmaril.Science.Astronomy.Noon.Civil

open Silmaril.Numeric TimeZone

noncomputable section

/-- The closed candidate window implied by an effective offset envelope in
    signed nanoseconds lies inside the zone's half-open nominal support. -/
def CoversCandidateWindow (zone : NamedZone) (wall : WallTime) (lower upper : Int) : Prop :=
  zone.start.denote.ticks ≤ wall.ticks - upper ∧ wall.ticks - lower < zone.stop.denote.ticks

/-- The named-zone snapshot uses the reference offsets everywhere it is supported. -/
def AgreesOnSupport (zone : NamedZone) (reference : Rules) : Prop :=
  ∀ instant : UnixTime, zone.rules.Supports instant →
    zone.rules.offsetAt? instant = reference.offsetAt? instant

/-- Compare the covered candidates with the exact inverse image of the supplied
    reference rules. Completeness and gap claims are relative to those rules. -/
def referenceCandidates (zone : NamedZone) (reference : Rules) (wall : WallTime) :
    CivilCandidates (nanosecondsToSeconds wall.ticks) :=
  candidateSet wall (zone.resolveLocal wall)
    (∀ instant : UnixTime, instant ∈ (zone.resolveLocal wall).candidates ↔ reference.Matches wall instant)

end

end Silmaril.Science.Astronomy.Noon.Civil
