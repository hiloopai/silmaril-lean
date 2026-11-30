# Local day assignment for an enclosed event time

`Silmaril.Science.Astronomy.EventDay.Thms` relates a supplied event-time
enclosure to a local calendar's boundaries. Each supported cell is half-open
`[start, next)`. Its label is a shared `DayIndex`, with day zero at proleptic
Gregorian 1970-01-01. The profile specifies how these integer labels attach to
local cells. Profiles can assign different labels to the same instant.

## Supplying the evidence

- Assign an `EventId` to a single occurrence under a fixed definition. Its kind
  distinguishes conjunction, a visibility criterion crossing, a visibility report,
  a solar term, a declaration, and a record. The identifier should distinguish
  the event definition, occurrence and any relevant observer or authority.
  Keep it constant across models only when they address that same occurrence.
- Supply `EventEvidence` with the provenance of the bound, its validity window,
  the applicable realizations with their model provenance, and a proof that
  each applicable realization in that window lies in the closed time enclosure.
  A phase or illuminated-fraction error alone gives no event-time bound. An
  upstream derivation would need to establish the relevant phase branch,
  rate, crossing, validity and time-scale calibration.
- Supply a `Profile` with a locality, a revision of its rules and explicit
  bounded label coverage. Coverage can omit days within the range. A schedule
  proves that each supported cell is nonempty and that earlier supported cells
  end by the start of later ones. Neighboring supported labels share the
  endpoint. Both endpoints need certified bounds even at the edge of coverage.
  The profile and boundary evidence can describe a historical or reconstructed
  rule, such as a local sunset or a selected civil offset. Callers provide the
  rule, its geographic and historical support, source revisions and any
  assumptions used to place its boundaries. If deriving a boundary from a
  local clock label, admit the allowed fold resolutions or restrict coverage
  where a fold or gap leaves that boundary unsupported. Zone lookup and the
  policy for interpreting local clock labels are caller responsibilities.
  [Named-zone transitions](named-zone-transitions.md)
- Express both event and boundary readings in real seconds since
  1970-01-01 00:00:00 TAI. Carry calibration uncertainty into the bounds.
  For example, the conventional TT(TAI) equivalence can convert readings
  from TT(TAI), and using UT1 requires sourced Earth-orientation evidence
  over the relevant interval. A historical reconstruction outside a dataset's
  support requires its own calibration and validity bounds. Use the joint
  compatibility predicate for shared calibrations or any dependency between a
  schedule and an occurrence.
  Lean checks the supplied interval proofs. Source identifiers record
  provenance, and the caller establishes source applicability.
  [Time scales and realizations](time-scales.md)

## Reading the result

`Evidence.Admits` takes the intersection of applicability, event validity and
joint compatibility. `Evidence.Consistent` requires a witness to an admitted
completion. For a covered label, the safe margin places the upper start bound
at or before the lower event bound and the upper event bound strictly before
the lower next-start bound. Given this margin and a consistency witness,
`robust_of_margin` assigns that label in every admitted completion.
`possible_iff_of_robust` proves that exactly that label is possible. At a shared
boundary the assignment goes to the following cell if its label is supported.

`candidate_of_possible` applies with or without the margin. Every permitted
assignment has a covered label whose outer cell intersects the event
enclosure. The outer cell uses the earliest possible start and the latest
possible next start, with the same strict upper endpoint. An intersection may
survive even when applicability, validity or compatibility rules out every
assignment to that label. The candidate predicate is restricted to the bounded
integer coverage. It provides a sound outer set. Enumeration and feasibility
checks depend on the caller's evidence. If candidates of two profiles for the same
event lie in the same integer range, `spread_of_candidate_bounds` bounds both
signed differences between permitted labels by the width of that range.

`Unsupported` means there is no permitted assignment. An event outside
coverage can be unsupported even when the evidence is consistent. `Ambiguous`
requires witnesses for two distinct permitted labels. Several candidates alone
give neither a feasibility witness nor ambiguity. A mix of admitted covered and
uncovered completions can give a possible label without robustness.

## Checks and scope

The checks use synthetic ten-second cells and artificial TAI readings. They
construct admitted completions for exact boundary equality, ambiguity across
adjacent days, partial coverage and a one-second profile shift. They also show
that a candidate can lack a permitted assignment. Sourced examples would need
separate evidence for their events, boundaries and calibration. Any assignment
from an ephemeris, observation, legal rule or historical reconstruction is
conditional on that evidence.

```sh
lake build --wfail +Silmaril.Science.Astronomy.EventDay.Thms \
  +Silmaril.Science.Astronomy.EventDay.Checks
scripts/check-layout.sh
```
