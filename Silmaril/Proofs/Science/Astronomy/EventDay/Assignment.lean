module

public import Silmaril.Science.Astronomy.EventDay.Defs

public section

namespace Silmaril.Proofs.Science.Astronomy.EventDay

open Silmaril.Numeric (DayIndex)
open Silmaril.Numeric.TimeScale (TAI)
open Silmaril.Science.Astronomy.EventDay

variable {event : EventId} {profile : Profile} {evidence : Evidence event profile}

theorem contains_unique {schedule : Schedule profile} {instant : TAI} {left right : DayIndex}
    (hleft : schedule.Contains left instant) (hright : schedule.Contains right instant) :
    left = right := by
  rcases lt_trichotomy left right with hlt | heq | hgt
  · have next_le := (schedule.ordered hleft.1 hright.1 hlt).trans hright.2.1
    exact (not_lt_of_ge next_le hleft.2.2).elim
  · exact heq
  · have next_le := (schedule.ordered hright.1 hleft.1 hgt).trans hleft.2.1
    exact (not_lt_of_ge next_le hright.2.2).elim

theorem robust_of_margin {day : DayIndex} (consistent : evidence.Consistent)
    (margin : evidence.SafeMargin day) : evidence.Robust day := by
  refine ⟨consistent, ?_⟩
  intro completion admitted
  have eventBound := evidence.eventTime.sound admitted.1 admitted.2.1
  have endpoints := evidence.boundaries.sound admitted.2.2.1 margin.1
  exact ⟨margin.1, (endpoints.1.2.trans margin.2.1).trans eventBound.1,
    eventBound.2.trans_lt (margin.2.2.trans_le endpoints.2.1)⟩

theorem possible_iff_of_robust {day other : DayIndex} (robust : evidence.Robust day) :
    evidence.Possible other ↔ other = day := by
  constructor
  · rintro ⟨completion, assigned⟩
    exact contains_unique assigned.2 (robust.2 completion assigned.1)
  · rintro rfl
    obtain ⟨completion, admitted⟩ := robust.1
    exact ⟨completion, admitted, robust.2 completion admitted⟩

theorem candidate_of_possible {day : DayIndex} (possible : evidence.Possible day) :
    evidence.Candidate day := by
  obtain ⟨completion, admitted, covered, afterStart, beforeNext⟩ := possible
  have eventBound := evidence.eventTime.sound admitted.1 admitted.2.1
  have endpoints := evidence.boundaries.sound admitted.2.2.1 covered
  exact ⟨covered, completion.occurrence.instant, eventBound,
    endpoints.1.1.trans afterStart, beforeNext.trans_le endpoints.2.2⟩

theorem spread_of_candidate_bounds {otherProfile : Profile} {other : Evidence event otherProfile}
    {left right lower upper : DayIndex}
    (bounds : ∀ day, evidence.Candidate day ∨ other.Candidate day → lower ≤ day ∧ day ≤ upper)
    (hleft : evidence.Possible left) (hright : other.Possible right) :
    left - right ≤ upper - lower ∧ right - left ≤ upper - lower := by
  have leftBounds := bounds left (Or.inl (candidate_of_possible hleft))
  have rightBounds := bounds right (Or.inr (candidate_of_possible hright))
  exact ⟨sub_le_sub leftBounds.2 rightBounds.1, sub_le_sub rightBounds.2 leftBounds.1⟩

end Silmaril.Proofs.Science.Astronomy.EventDay
