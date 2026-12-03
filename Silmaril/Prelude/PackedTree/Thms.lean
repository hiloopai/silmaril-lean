module

public import Silmaril.Prelude.PackedTree.Defs
import Silmaril.Proofs.Prelude.PackedTree.Core

@[expose] public section

namespace Silmaril.PackedTree

theorem lookup_eq_flatten (tree : Tree) (position : Nat) :
    tree.lookup position = Tree.lookupList tree.segments position :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_eq_flatten tree position

theorem lookup_contains (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : segment.contains position :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_contains tree h

theorem lookup_offset (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : offset = segment.localOffset position :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_offset tree h

theorem lookup_mem_segments (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : segment ∈ tree.segments :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_mem_segments tree h

theorem lookup_unique_cover (tree : Tree) {position : Nat}
    {chosen other : Segment} {offset : Nat}
    (hlookup : tree.lookup position = some (chosen, offset))
    (hother : other ∈ tree.segments) (hcontains : other.contains position) :
    other = chosen :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_unique_cover_shape tree.shape tree.valid hlookup hother hcontains

theorem lookup_none_iff (tree : Tree) (position : Nat) :
    tree.lookup position = none ↔ ¬ tree.contains position :=
  Silmaril.Proofs.Prelude.PackedTree.lookup_none_iff tree position

theorem read?_eq_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    tree.read? position = segment.bytes.get? offset :=
  Silmaril.Proofs.Prelude.PackedTree.read?_eq_of_lookup tree h

theorem read?_some_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    ∃ value, tree.read? position = some value :=
  Silmaril.Proofs.Prelude.PackedTree.read?_some_of_lookup tree h

theorem read?_none_iff (tree : Tree) (position : Nat) :
    tree.read? position = none ↔ ¬ tree.contains position :=
  Silmaril.Proofs.Prelude.PackedTree.read?_none_iff tree position

theorem contains?_eq_true_iff (tree : Tree) (position : Nat) :
    tree.contains? position = true ↔ tree.contains position :=
  Silmaril.Proofs.Prelude.PackedTree.contains?_eq_true_iff tree position

theorem footprint_eq_union (tree : Tree) :
    tree.footprint = {position | ∃ segment ∈ tree.segments,
      position ∈ Tree.interval segment.start segment.length} :=
  Silmaril.Proofs.Prelude.PackedTree.footprint_eq_union tree

theorem flatten_map (tree : Tree) :
    tree.flatten = tree.segments.map (fun s => (s.start, s.bytes)) :=
  Silmaril.Proofs.Prelude.PackedTree.flatten_map tree

theorem adjacent_allowed (left right : Segment) (h : left.stop = right.start) :
    left.stop ≤ right.start :=
  Silmaril.Proofs.Prelude.PackedTree.adjacent_allowed left right h

theorem overlap_rejected (left right : Segment) (h : right.start < left.stop) :
    ¬ left.stop ≤ right.start :=
  Silmaril.Proofs.Prelude.PackedTree.overlap_rejected left right h

end Silmaril.PackedTree
