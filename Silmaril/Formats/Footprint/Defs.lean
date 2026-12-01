module

public import Silmaril.Formats.FileSpan.Defs

/-! # Loss-aware source footprints

A `Footprint` records a list of file-tagged source ranges together with a
`Coverage` tag that says whether those ranges exhaust all relevant source
content (`Complete`) or whether some bytes may be missing or unobserved
(`Partial`).

## Design principles

- **Do not conflate unknown source with known empty.** A `Partial` footprint
  with no ranges is different from a `Complete` footprint with no ranges.
  The former admits unknown content; the latter asserts there is none.
- **Do not assume extents recover content.** The hull of a footprint's ranges
  bounds the spans but does not imply that every byte in that interval was
  observed. Use `ExactlyCovered` to assert that.
- **Safe hull.** `safeHull` refuses to return a bounding span for a `Partial`
  footprint, preventing callers from treating a loss-aware interval as if it
  were fully known. -/

@[expose] public section

namespace Silmaril.Formats.Footprint

/-- Whether a footprint's ranges cover all relevant source bytes.
`partial` is a Lean 4 keyword so this uses `incomplete`/`complete`. -/
inductive Coverage where
  | incomplete  -- some bytes may be missing or not yet observed
  | complete    -- all relevant source bytes are accounted for
  deriving DecidableEq, Repr

universe u

/-- A source footprint: a coverage tag and an ordered list of file-tagged ranges. -/
structure Footprint (FileId : Type u) where
  coverage : Coverage
  ranges   : List (FileSpan.FileSpan FileId)
  deriving Repr

variable {FileId : Type u} [DecidableEq FileId]

namespace Footprint

/-- A complete footprint with no ranges: asserts the source is empty. -/
def empty : Footprint FileId :=
  { coverage := .complete, ranges := [] }

/-- A complete footprint covering a single span. -/
def singleton (s : FileSpan.FileSpan FileId) : Footprint FileId :=
  { coverage := .complete, ranges := [s] }

/-- An incomplete footprint covering a single observed span; source may have more. -/
def incompleteSingleton (s : FileSpan.FileSpan FileId) : Footprint FileId :=
  { coverage := .incomplete, ranges := [s] }

/-- Merge two footprints. The result is `complete` only when both inputs are. -/
def merge (a b : Footprint FileId) : Footprint FileId :=
  { coverage := if a.coverage == .complete && b.coverage == .complete then .complete else .incomplete
    ranges   := a.ranges ++ b.ranges }

/-- The tightest bounding span covering all ranges, or `none` if the ranges
cross multiple files or are empty. Only returned for `Complete` footprints;
a `Partial` footprint's hull is not safe to use as a coverage claim. -/
def safeHull (fp : Footprint FileId) : Option (FileSpan.FileSpan FileId) :=
  match fp.coverage with
  | .incomplete => none
  | .complete   => FileSpan.hull fp.ranges

/-- `ExactlyCovered` holds when the hull (if it exists) equals the union of all
ranges, i.e., there are no gaps between the minimum start and maximum stop.
An empty footprint satisfies this trivially (hull is `none`). -/
def ExactlyCovered (fp : Footprint FileId) : Prop :=
  match fp.safeHull with
  | none   => fp.ranges = []
  | some h =>
    ∀ pos, h.span.start ≤ pos → pos < h.span.stop →
      ∃ r ∈ fp.ranges, r.span.start ≤ pos ∧ pos < r.span.stop

end Footprint

end Silmaril.Formats.Footprint
