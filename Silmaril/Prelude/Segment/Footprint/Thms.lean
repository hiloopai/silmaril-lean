module

public import Silmaril.Prelude.Segment.Footprint.Defs
import Silmaril.Proofs.Prelude.Segment.Footprint.Basic

@[expose] public section

namespace Silmaril.PossibleString.Footprint

universe u
variable {α : Type u}

theorem actual_segment_eq (s : Segment α) : actualSegment s = ofSegment s :=
  Proofs.Prelude.Segment.Footprint.actual_segment_eq s

theorem actual_prefix_eq (s : Total α) (length : Nat) :
    actualPrefix s length = ofPrefix s length :=
  Proofs.Prelude.Segment.Footprint.actual_prefix_eq s length

theorem actual_sparse_le {p : Point α} (s : Segment.Sparse p) :
    actualSparse s ≤ sparseShape s :=
  Proofs.Prelude.Segment.Footprint.actual_sparse_le s

theorem actual_segment_map_eq (m : SegmentMap α) :
    actualSegmentMap m = ofSegmentList m.segments :=
  Proofs.Prelude.Segment.Footprint.actual_segment_map_eq m

end Silmaril.PossibleString.Footprint
