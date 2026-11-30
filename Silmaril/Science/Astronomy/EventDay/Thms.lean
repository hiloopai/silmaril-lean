module

public import Silmaril.Science.Astronomy.EventDay.Defs
import Silmaril.Proofs.Science.Astronomy.EventDay.Assignment

public section

namespace Silmaril.Science.Astronomy.EventDay

open Silmaril.Numeric (DayIndex)
open Silmaril.Numeric.TimeScale (TAI)

variable {event : EventId} {profile : Profile}

theorem Schedule.contains_start (schedule : Schedule profile) {day : DayIndex}
    (covered : profile.coverage.Covers day) : schedule.Contains day (schedule.boundary day) :=
  ⟨covered, le_rfl, schedule.nonempty covered⟩

theorem Schedule.excludes_next (schedule : Schedule profile) (day : DayIndex) :
    ¬ schedule.Contains day (schedule.boundary (day + 1)) :=
  fun contained => lt_irrefl _ contained.2.2

theorem Schedule.contains_unique {schedule : Schedule profile} {instant : TAI}
    {left right : DayIndex}
    (hleft : schedule.Contains left instant) (hright : schedule.Contains right instant) :
    left = right :=
  Proofs.Science.Astronomy.EventDay.contains_unique hleft hright

namespace Evidence

variable {evidence : Evidence event profile}

/-- A witnessed family of completions with a safe margin has a robust label. -/
theorem robust_of_margin {day : DayIndex} (consistent : evidence.Consistent)
    (margin : evidence.SafeMargin day) : evidence.Robust day :=
  Proofs.Science.Astronomy.EventDay.robust_of_margin consistent margin

/-- Robustness gives existence of the label and rules out every other label. -/
theorem possible_iff_of_robust {day other : DayIndex} (robust : evidence.Robust day) :
    evidence.Possible other ↔ other = day :=
  Proofs.Science.Astronomy.EventDay.possible_iff_of_robust robust

/-- Every permitted assignment lies in the outer candidate set. -/
theorem candidate_of_possible {day : DayIndex} (possible : evidence.Possible day) :
    evidence.Candidate day :=
  Proofs.Science.Astronomy.EventDay.candidate_of_possible possible

/-- Common bounds on two profiles' candidates bound their label difference for this event. -/
theorem spread_of_candidate_bounds {otherProfile : Profile} {other : Evidence event otherProfile}
    {left right lower upper : DayIndex}
    (bounds : ∀ day, evidence.Candidate day ∨ other.Candidate day → lower ≤ day ∧ day ≤ upper)
    (hleft : evidence.Possible left) (hright : other.Possible right) :
    left - right ≤ upper - lower ∧ right - left ≤ upper - lower :=
  Proofs.Science.Astronomy.EventDay.spread_of_candidate_bounds bounds hleft hright

end Evidence

end Silmaril.Science.Astronomy.EventDay
