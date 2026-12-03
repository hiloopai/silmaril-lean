module

public import Silmaril.Prelude.PackedTree.Defs

public section

namespace Silmaril.Proofs.Prelude.PackedTree

open Silmaril.PackedTree

theorem lookupList_append (left right : List Segment) (position : Nat) :
    Tree.lookupList (left ++ right) position =
      match Tree.lookupList left position with
      | some result => some result
      | none => Tree.lookupList right position := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.cons_append, Tree.lookupList]
    by_cases h : head.contains position
    · simp [h]
    · simp [h, ih]

theorem lookupShape_eq_lookupList (shape : Shape) (position : Nat) :
    Tree.lookupShape shape position = Tree.lookupList shape.segments position := by
  induction shape with
  | empty => rfl
  | leaf segment => rfl
  | node left right ihLeft ihRight =>
    simp only [Tree.lookupShape, Shape.segments, lookupList_append, ihLeft, ihRight]
    rfl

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

theorem lookup_eq_lookupList (tree : Tree) (position : Nat) :
    tree.lookup position = Tree.lookupList tree.segments position := by
  exact lookupShape_eq_lookupList tree.shape position

theorem lookup_contains (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : segment.contains position :=
  (contains_of_lookupList ((lookup_eq_lookupList tree position).symm ▸ h)).1

theorem lookup_offset (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : offset = segment.localOffset position :=
  (contains_of_lookupList ((lookup_eq_lookupList tree position).symm ▸ h)).2

theorem get?_some_of_contains (segment : Segment) {position : Nat}
    (h : segment.contains position) :
    ∃ value, segment.bytes.get? (segment.localOffset position) = some value := by
  refine ⟨UInt8.ofNat (segment.bytes.byte (segment.localOffset position)), ?_⟩
  simp only [KBytes.get?]
  have hoff : segment.localOffset position < segment.bytes.len := by
    simp only [Segment.localOffset, Segment.contains, Segment.stop, Segment.length] at h ⊢
    omega
  simp [hoff]

theorem read?_some_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    ∃ value, tree.read? position = some value := by
  have hc := lookup_contains tree h
  have ho := lookup_offset tree h
  rcases get?_some_of_contains segment hc with ⟨value, hv⟩
  refine ⟨value, ?_⟩
  simp [Tree.read?, h, ho, hv]

theorem read?_eq_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    tree.read? position = segment.bytes.get? offset := by
  simp [Tree.read?, h]

theorem contains?_eq_true_iff (tree : Tree) (position : Nat) :
    tree.contains? position = true ↔ tree.contains position := by
  simp [Tree.contains?]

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
  rw [lookup_eq_lookupList, lookupList_none_iff]
  simp [Tree.contains, Tree.footprint]

theorem footprint_eq_union (tree : Tree) :
    tree.footprint = {position | ∃ segment ∈ tree.segments,
      position ∈ Tree.interval segment.start segment.length} := by
  rfl

theorem support_point_eq_footprint (tree : Tree) :
    PossibleString.support tree.point = tree.footprint := by
  ext position
  constructor
  · intro h
    rcases h with ⟨value, hvalue⟩
    rcases hvalue with ⟨segment, hsegment, hpoint⟩
    by_cases hread : segment.read? position = none
    · simp [Segment.point, hread] at hpoint
    · rcases Option.ne_none_iff_exists'.mp hread with ⟨value', hvalue'⟩
      have hcontains' : segment.contains position := by
        simp [Segment.read?] at hvalue'
        exact hvalue'.1
      exact ⟨segment, hsegment, hcontains'⟩
  · intro h
    rcases h with ⟨segment, hsegment, hcontains⟩
    rcases get?_some_of_contains segment hcontains with ⟨value, hvalue⟩
    refine ⟨value, segment, hsegment, ?_⟩
    simp [Segment.point, Segment.read?, hcontains, hvalue]

theorem flatten_map (tree : Tree) :
    tree.flatten = tree.segments.map (fun s => (s.start, s.bytes)) := rfl

theorem adjacent_allowed (left right : Segment) (h : left.stop = right.start) :
    left.stop ≤ right.start := by omega

theorem overlap_rejected (left right : Segment) (h : right.start < left.stop) :
    ¬ left.stop ≤ right.start := by omega

end Silmaril.Proofs.Prelude.PackedTree
