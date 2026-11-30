module

public import Silmaril.Numeric.TimeZone.Policy.Defs

public section

namespace Silmaril.Proofs.Numeric.TimeZone.Policy

open Silmaril.Numeric.TimeZone Silmaril.Numeric.Timestamp

private theorem map_policyAt (start stop : UnixTime) (initial : OffsetPolicy)
    (instant : UnixTime) (changes : List PolicyChange) :
    (PolicySchedule.Internal.policyAt? start stop initial instant changes).map
        (fun policy => Offset.ofSeconds policy.totalSeconds) =
      (Schedule.Internal.segmentsFrom start stop (Offset.ofSeconds initial.totalSeconds)
        ((changes.map PolicyChange.toSecondTransition).map SecondTransition.toTransition)).findSome?
          (fun segment => if segment.Contains instant then some segment.offset else none) := by
  induction changes generalizing start initial with
  | nil =>
    by_cases h : start.ticks ≤ instant.ticks ∧ instant.ticks < stop.ticks <;>
      simp [PolicySchedule.Internal.policyAt?, Schedule.Internal.segmentsFrom, Segment.Contains, h]
  | cons change rest ih =>
    by_cases h : start.ticks ≤ instant.ticks ∧ instant.ticks < change.instant.denote.ticks <;>
      simp [PolicySchedule.Internal.policyAt?, Schedule.Internal.segmentsFrom, Segment.Contains,
        PolicyChange.toSecondTransition, SecondTransition.toTransition, h, ih]

theorem policyAt_map (schedule : PolicySchedule) (instant : UnixTime) :
    (schedule.policyAt? instant).map (fun policy => Offset.ofSeconds policy.totalSeconds) =
      schedule.namedZone.rules.offsetAt? instant :=
  map_policyAt _ _ _ _ _

end Silmaril.Proofs.Numeric.TimeZone.Policy
