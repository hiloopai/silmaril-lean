module

public import Silmaril.Numeric.TimeZone.Policy.Defs
public import Silmaril.Numeric.TimeZone.Named.Thms
public import Silmaril.Numeric.TimeZone.Thms
import Silmaril.Proofs.Numeric.TimeZone.Policy.Projection

public section

namespace Silmaril.Numeric.TimeZone.PolicySchedule

/-- The signed source decomposition projects to exactly the offset used by conversion. -/
theorem policyAt_map (schedule : PolicySchedule) (instant : UnixTime) :
    (schedule.policyAt? instant).map (fun policy => Offset.ofSeconds policy.totalSeconds) =
      schedule.namedZone.rules.offsetAt? instant :=
  Proofs.Numeric.TimeZone.Policy.policyAt_map schedule instant

/-- A source decomposition is available exactly on the projected zone's support. -/
theorem policyAt_isSome_iff (schedule : PolicySchedule) (instant : UnixTime) :
    (schedule.policyAt? instant).isSome = true ↔ schedule.namedZone.Supports instant := by
  have identity : instant.denote = instant := congrArg Timestamp.Ticks.mk (Int.mul_one _)
  change _ ↔ schedule.namedZone.rules.Supports instant.denote
  rw [identity, ← Rules.offsetAt_isSome_iff, ← policyAt_map, Option.isSome_map]

end Silmaril.Numeric.TimeZone.PolicySchedule
