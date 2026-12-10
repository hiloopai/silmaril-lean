module

public import Silmaril.Numeric.DayIndex.Defs
public import Silmaril.Numeric.TimeScale.Defs

/-! # Assigning enclosed event times to local days

Calendar boundaries and event times are supplied on the same physical TAI axis.
Each profile specifies which local day labels it supports. See
`docs/projects/numerics/astronomical-event-day.md` for the evidence contract.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.EventDay

open Silmaril.Numeric
open TimeScale (Source TAI Window)

/-- The kind is part of the identity even when two events have the same time. -/
inductive EventKind where
  | conjunction | visibilityCriterion | visibilityReport | solarTerm | declaration | record
  deriving DecidableEq

/-- A caller-assigned identifier for one occurrence under a fixed event definition. -/
structure EventId where
  kind : EventKind
  occurrence : String
  deriving DecidableEq

/-- One model's realization of the specified occurrence, calibrated to TAI. -/
structure Occurrence (event : EventId) where
  model : Source
  instant : TAI

/-- Closed uncertainty interval on TAI. Equal endpoints give an exact reading. -/
structure Enclosure where
  earliest : TAI
  latest : TAI
  ordered : earliest.seconds ≤ latest.seconds

def Enclosure.Contains (bounds : Enclosure) (instant : TAI) : Prop :=
  bounds.earliest.seconds ≤ instant.seconds ∧ instant.seconds ≤ bounds.latest.seconds

/-- The supplier certifies the time bound for applicable models in the validity window. -/
structure EventEvidence (event : EventId) where
  source : Source
  validity : Window
  applicable : Occurrence event → Prop
  time : Enclosure
  sound : ∀ {o}, applicable o → validity.Contains o.instant → time.Contains o.instant

/-- A bounded label range with optional holes in its support. -/
structure Coverage where
  first : DayIndex
  stop : DayIndex
  ordered : first ≤ stop
  supported : DayIndex → Prop := fun _ => True

def Coverage.Covers (coverage : Coverage) (day : DayIndex) : Prop :=
  coverage.first ≤ day ∧ day < coverage.stop ∧ coverage.supported day

/-- Locality and the revision of its day-label and boundary rules. -/
structure Profile where
  locality : String
  rules : Source
  coverage : Coverage

/-- Each supported day starts at its indexed boundary and ends at the next one.
Only covered cells constrain the schedule. Neighbors share their common endpoint. -/
structure Schedule (profile : Profile) where
  source : Source
  boundary : DayIndex → TAI
  nonempty : ∀ {day}, profile.coverage.Covers day →
    (boundary day).seconds < (boundary (day + 1)).seconds
  ordered : ∀ {left right}, profile.coverage.Covers left → profile.coverage.Covers right →
    left < right → (boundary (left + 1)).seconds ≤ (boundary right).seconds

def Schedule.Contains {profile : Profile} (schedule : Schedule profile)
    (day : DayIndex) (instant : TAI) : Prop :=
  profile.coverage.Covers day ∧
    (schedule.boundary day).seconds ≤ instant.seconds ∧
    instant.seconds < (schedule.boundary (day + 1)).seconds

/-- Enclosures certified at both boundaries of each covered cell in applicable schedules. -/
structure BoundaryEvidence (profile : Profile) where
  source : Source
  applicable : Schedule profile → Prop
  bound : DayIndex → Enclosure
  sound : ∀ {schedule day}, applicable schedule → profile.coverage.Covers day →
    (bound day).Contains (schedule.boundary day) ∧
    (bound (day + 1)).Contains (schedule.boundary (day + 1))

structure Completion (event : EventId) (profile : Profile) where
  occurrence : Occurrence event
  schedule : Schedule profile

/-- Joint evidence for an event and a profile. Compatibility can constrain shared
calibration data and other dependencies between the event model and the schedule. -/
structure Evidence (event : EventId) (profile : Profile) where
  eventTime : EventEvidence event
  boundaries : BoundaryEvidence profile
  compatible : Completion event profile → Prop

namespace Evidence

variable {event : EventId} {profile : Profile} (evidence : Evidence event profile)

def Admits (completion : Completion event profile) : Prop :=
  evidence.eventTime.applicable completion.occurrence ∧
    evidence.eventTime.validity.Contains completion.occurrence.instant ∧
    evidence.boundaries.applicable completion.schedule ∧ evidence.compatible completion

/-- At least one joint completion satisfies the supplied evidence. -/
def Consistent : Prop := ∃ completion, evidence.Admits completion

def Assigns (completion : Completion event profile) (day : DayIndex) : Prop :=
  evidence.Admits completion ∧ completion.schedule.Contains day completion.occurrence.instant

def Possible (day : DayIndex) : Prop := ∃ completion, evidence.Assigns completion day

/-- Every admitted completion assigns this label, and at least one such completion exists. -/
def Robust (day : DayIndex) : Prop :=
  evidence.Consistent ∧ ∀ completion, evidence.Admits completion →
    completion.schedule.Contains day completion.occurrence.instant

/-- There is no permitted assignment. This includes absent coverage and inconsistent evidence. -/
def Unsupported : Prop := ¬ ∃ day, evidence.Possible day

/-- Two distinct labels have permitted assignments for the same event and profile. -/
def Ambiguous : Prop :=
  ∃ left right, left ≠ right ∧ evidence.Possible left ∧ evidence.Possible right

/-- The entire event enclosure is inside the cell for every allowed pair of boundaries. -/
def SafeMargin (day : DayIndex) : Prop :=
  profile.coverage.Covers day ∧
    (evidence.boundaries.bound day).latest.seconds ≤ evidence.eventTime.time.earliest.seconds ∧
    evidence.eventTime.time.latest.seconds < (evidence.boundaries.bound (day + 1)).earliest.seconds

/-- The event enclosure intersects the outer half-open cell for a covered label. -/
def Candidate (day : DayIndex) : Prop :=
  profile.coverage.Covers day ∧ ∃ instant,
    evidence.eventTime.time.Contains instant ∧
    (evidence.boundaries.bound day).earliest.seconds ≤ instant.seconds ∧
    instant.seconds < (evidence.boundaries.bound (day + 1)).latest.seconds

end Evidence

end Silmaril.Science.Astronomy.EventDay
