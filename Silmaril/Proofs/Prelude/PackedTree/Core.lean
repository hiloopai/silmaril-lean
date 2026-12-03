module

public import Silmaril.Prelude.PackedTree.Defs

public section

namespace Silmaril.Proofs.Prelude.PackedTree

open Silmaril.PackedTree

theorem contains_of_lookupList {segments : List Segment} {position : Nat}
    {segment : Segment} {offset : Nat}
    (h : Tree.lookupList segments position = some (segment, offset)) :
    segment.contains position ∧ offset = segment.localOffset position := by
  induction segments with
  | nil => simp [Tree.lookupList] at h
  | cons head tail ih =>
    simp only [Tree.lookupList] at h
    split at h
    · cases h
      simp_all
    · exact ih h

theorem lookup_contains (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : segment.contains position :=
  (contains_of_lookupList h).1

theorem lookup_offset (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : offset = segment.localOffset position :=
  (contains_of_lookupList h).2

theorem read?_eq_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    tree.read? position = segment.bytes.get? offset := by
  simp [Tree.read?, h]

theorem point_eq_union (tree : Tree) :
    tree.point = fun position => {value | ∃ segment ∈ tree.segments, value ∈ segment.point position} := rfl

theorem lookupList_none_iff (segments : List Segment) (position : Nat) :
    Tree.lookupList segments position = none ↔ ∀ segment ∈ segments, ¬ segment.contains position := by
  induction segments with
  | nil => simp [Tree.lookupList]
  | cons head tail ih =>
    simp only [Tree.lookupList]
    by_cases hh : head.contains position
    · simp [hh]
    · simp [hh, ih]

theorem lookup_none_iff (tree : Tree) (position : Nat) :
    tree.lookup position = none ↔ ¬ tree.contains position := by
  rw [Tree.lookup, lookupList_none_iff]
  simp [Tree.contains, Tree.footprint]

theorem footprint_eq_union (tree : Tree) :
    tree.footprint = {position | ∃ segment ∈ tree.segments,
      position ∈ Tree.interval segment.start segment.length} := by
  rfl

theorem flatten_map (tree : Tree) :
    tree.flatten = tree.segments.map (fun s => (s.start, s.bytes)) := rfl

theorem adjacent_allowed (left right : Segment) (h : left.stop = right.start) :
    left.stop ≤ right.start := by omega

theorem overlap_rejected (left right : Segment) (h : right.start < left.stop) :
    ¬ left.stop ≤ right.start := by omega

end Silmaril.Proofs.Prelude.PackedTree
