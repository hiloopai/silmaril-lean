module

public import Silmaril.Prelude.Segment.Footprint.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Point.Thms
public import Silmaril.Prelude.PossibleString.Footprint.Interval.Thms
import Silmaril.Proofs.Prelude.Segment.Basic

@[expose] public section

namespace Silmaril.Proofs.Prelude.Segment.Footprint

open Silmaril.PossibleString
open Silmaril.PossibleString.Footprint

universe u
variable {α : Type u}

theorem actual_segment_eq (s : Segment α) : actualSegment s = ofSegment s := by
  apply Footprint.ext
  intro i
  by_cases h : s.start ≤ i ∧ i < s.start + s.len
  · simp [actualSegment, ofSegment, Segment.point, Footprint.ofSupport, support, h,
      Footprint.ofInterval, Interval.toSet, Interval.mem_iff]
  · simp [actualSegment, ofSegment, Segment.point, Footprint.ofSupport, support, h,
      Footprint.ofInterval, Interval.toSet, Interval.mem_iff]

theorem actual_prefix_eq (s : Total α) (length : Nat) :
    actualPrefix s length = ofPrefix s length := by
  apply Footprint.ext
  intro i
  by_cases h : i < length
  · simp [actualPrefix, ofPrefix, Total.prefixPoint, Footprint.ofSupport,
      support, Total.point, h, Footprint.ofInterval, Interval.toSet, Interval.mem_iff]
  · simp [actualPrefix, ofPrefix, Total.prefixPoint, Footprint.ofSupport,
      support, Total.point, h, Footprint.ofInterval, Interval.toSet, Interval.mem_iff]

theorem actual_sparse_le {p : Point α} (s : Segment.Sparse p) :
    actualSparse s ≤ sparseShape s := by
  intro i hi
  exact restrict_support_subset p s.start s.len hi

theorem actual_segment_map_eq (m : SegmentMap α) :
    actualSegmentMap m = ofSegmentList m.segments := by
  have aux : ∀ xs : List (Segment α),
      ofSupport (xs.foldr (fun s q => pointSup s.point q) empty) =
        xs.foldr (fun s q => ofSegment s ⊔ q) ⊥ := by
    intro xs
    induction xs with
    | nil =>
      apply Footprint.ext
      intro i
      simp [Footprint.ofSupport, support, empty]
    | cons s ss ih =>
      simp only [List.foldr]
      rw [Footprint.ofSupport_pointSup]
      have hs : ofSupport s.point = ofSegment s := actual_segment_eq s
      rw [hs, ih]
  simpa [actualSegmentMap, SegmentMap.point, ofSegmentList] using aux m.segments

end Silmaril.Proofs.Prelude.Segment.Footprint
