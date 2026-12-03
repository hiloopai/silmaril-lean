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

theorem read?_eq_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    tree.read? position = segment.bytes.get? offset :=
  Silmaril.Proofs.Prelude.PackedTree.read?_eq_of_lookup tree h

theorem point_eq_union (tree : Tree) :
    tree.point = fun position => {value | ∃ segment ∈ tree.segments, value ∈ segment.point position} :=
  Silmaril.Proofs.Prelude.PackedTree.point_eq_union tree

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

theorem checked_segments (segments : List Segment) (h : Ordered segments) :
    (Tree.checked segments h).segments = segments := rfl

/-! A checked gap lookup.  The first segment ends at `2`, the next starts at `5`, and `3` is a hole. -/
def checkedGapLeft : Segment :=
  { start := 0, bytes := KBytes.leaf 2 0x4241, positive := by decide, wellFormed := by decide }

def checkedGapRight : Segment :=
  { start := 5, bytes := KBytes.leaf 1 0x43, positive := by decide, wellFormed := by decide }

def checkedOverlap : Segment :=
  { start := 1, bytes := KBytes.leaf 1 0x44, positive := by decide, wellFormed := by decide }

def checkedGapTree : Tree :=
  ⟨[checkedGapLeft, checkedGapRight], by
    simp [Ordered, checkedGapLeft, checkedGapRight, Segment.stop, Segment.length]
    decide⟩

example : checkedGapTree.lookup 3 = none := by
  decide

example : ¬ Ordered [checkedGapLeft, checkedOverlap] := by
  intro h
  have bound := h.1 checkedOverlap (by simp)
  simp [checkedGapLeft, checkedOverlap, Segment.stop, Segment.length] at bound
  have length : (KBytes.leaf 2 16961).len = 2 := rfl
  omega

end Silmaril.PackedTree
