module

public import Silmaril.Prelude.Segment.Thms
public import Silmaril.Prelude.SegmentMap.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Point
public import Silmaril.Prelude.PossibleString.Footprint.Interval

@[expose] public section

namespace Silmaril.PossibleString.Footprint

universe u
variable {α : Type u}

/-- The shape footprint of an exact segment. -/
def ofSegment (s : Segment α) : Footprint :=
  ofInterval ⟨s.start, s.start + s.len⟩

/-- The actual support footprint of an exact segment. -/
def actualSegment (s : Segment α) : Footprint := ofSupport s.point

/-- The shape footprint of a total stream prefix. -/
def ofPrefix (_s : Total α) (length : Nat) : Footprint :=
  ofInterval ⟨0, length⟩

/-- The actual support footprint of a total stream prefix. -/
def actualPrefix (s : Total α) (length : Nat) : Footprint :=
  ofSupport (s.prefixPoint length)

/-- The shape footprint of a segment-map list. -/
def ofSegmentList (segments : List (Segment α)) : Footprint :=
  segments.foldr (fun s q => ofSegment s ⊔ q) ⊥

/-- The actual support footprint of a disjoint segment map. -/
def actualSegmentMap (m : SegmentMap α) : Footprint := ofSupport m.point

/-- A bounded sparse subsegment contributes only support within its declared shape. -/
def actualSparse {p : Point α} (s : Segment.Sparse p) : Footprint :=
  ofSupport s.point

def sparseShape {p : Point α} (s : Segment.Sparse p) : Footprint :=
  ofInterval ⟨s.start, s.start + s.len⟩

end Silmaril.PossibleString.Footprint
