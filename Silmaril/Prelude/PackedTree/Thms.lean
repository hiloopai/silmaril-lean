module

public import Silmaril.Prelude.PackedTree.Defs
import Silmaril.Proofs.Prelude.PackedTree.Core

@[expose] public section

namespace Silmaril.PackedTree

open Silmaril.Proofs.Prelude.PackedTree

theorem lookup_contains (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : segment.contains position :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_contains tree h

theorem lookup_offset (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : offset = segment.localOffset position :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_offset tree h

theorem lookup_eq_lookupList (tree : Tree) (position : Nat) :
    tree.lookup position = Tree.lookupList tree.segments position :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_eq_lookupList tree position

theorem read?_eq_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    tree.read? position = segment.bytes.get? offset :=
  Silmaril.Proofs.Prelude.PackedTree.read?_eq_of_lookup tree h

theorem read?_some_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    ∃ value, tree.read? position = some value :=
  Silmaril.Proofs.Prelude.PackedTree.read?_some_of_lookup tree h

theorem point_eq_union (tree : Tree) :
    tree.point = fun position => {value | ∃ segment ∈ tree.segments, value ∈ segment.point position} :=
  Silmaril.Proofs.Prelude.PackedTree.point_eq_union tree

theorem support_point_eq_footprint (tree : Tree) :
    PossibleString.support tree.point = tree.footprint :=
  Silmaril.Proofs.Prelude.PackedTree.support_point_eq_footprint tree

theorem contains?_eq_true_iff (tree : Tree) (position : Nat) :
    tree.contains? position = true ↔ tree.contains position :=
  Silmaril.Proofs.Prelude.PackedTree.contains?_eq_true_iff tree position

theorem lookup_none_iff (tree : Tree) (position : Nat) :
    tree.lookup position = none ↔ ¬ tree.contains position :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_none_iff tree position

theorem footprint_eq_union (tree : Tree) :
    tree.footprint = {position | ∃ segment ∈ tree.segments, position ∈ Tree.interval segment.start segment.length} :=
  Silmaril.Proofs.Prelude.PackedTree.footprint_eq_union tree

theorem flatten_map (tree : Tree) : tree.flatten = tree.segments.map (fun s => (s.start, s.bytes)) :=
  Silmaril.Proofs.Prelude.PackedTree.flatten_map tree

theorem adjacent_allowed (left right : Segment) (h : left.stop = right.start) :
    left.stop ≤ right.start :=
  Silmaril.Proofs.Prelude.PackedTree.adjacent_allowed left right h

theorem overlap_rejected (left right : Segment) (h : right.start < left.stop) :
    ¬ left.stop ≤ right.start :=
  Silmaril.Proofs.Prelude.PackedTree.overlap_rejected left right h

theorem checked_segments (shape : Shape) (h : Ordered shape.segments) :
    (Tree.checked shape h).segments = shape.segments := rfl

/-! A checked gap lookup.  The first segment ends at `2`, the next starts at `5`, and `3` is a hole. -/
def checkedGapLeft : Segment :=
  { start := 0, bytes := KBytes.leaf 2 0x4241, positive := by decide, wellFormed := by decide }

def checkedGapRight : Segment :=
  { start := 5, bytes := KBytes.leaf 1 0x43, positive := by decide, wellFormed := by decide }

def checkedZero : Segment :=
  { start := 8, bytes := KBytes.leaf 1 0, positive := by decide, wellFormed := by decide }

def checkedZeroTree : Tree := Tree.singleton checkedZero

def checkedOverlap : Segment :=
  { start := 1, bytes := KBytes.leaf 1 0x44, positive := by decide, wellFormed := by decide }

def checkedGapTree : Tree :=
  ⟨.node (.leaf checkedGapLeft) (.leaf checkedGapRight), by
    simp only [Shape.segments, List.cons_append, List.nil_append, Ordered, List.mem_singleton]
    constructor
    · intro child hchild
      subst child
      simp [checkedGapLeft, checkedGapRight, Segment.stop, Segment.length]
      have length : (KBytes.leaf 2 16961).len = 2 := rfl
      omega
    · constructor
      · intro child hchild
        simp at hchild
      · trivial⟩

example : checkedGapTree.lookup 3 = none := by
  decide

example : checkedGapTree.contains? 3 = false := by
  decide

example : checkedGapTree.contains? 1 = true := by
  decide

example : checkedGapTree.read? 1 = some 0x42 := by
  decide

example : checkedGapTree.read? 3 = none := by
  decide

example : checkedZeroTree.read? 8 = some 0 := by
  decide

example : ∃ offset, checkedGapTree.lookup 1 = some (checkedGapLeft, offset) ∧ offset = 1 := by
  refine ⟨1, ?_, by decide⟩
  rfl

example : checkedGapTree.footprint = PossibleString.support checkedGapTree.point := by
  symm
  exact support_point_eq_footprint checkedGapTree

example : ¬ Ordered [checkedGapLeft, checkedOverlap] := by
  intro h
  have bound := h.1 checkedOverlap (by simp)
  simp [checkedGapLeft, checkedOverlap, Segment.stop, Segment.length] at bound
  have length : (KBytes.leaf 2 16961).len = 2 := rfl
  omega

end Silmaril.PackedTree
