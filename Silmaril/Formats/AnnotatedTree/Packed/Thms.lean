module

public import Silmaril.Formats.AnnotatedTree.Packed.Defs
import Silmaril.Proofs.Formats.AnnotatedTree.Packed.Basic

public section

/-!
# Packed node sequences: coherence theorems

The checked facts about the pre-order packed encoding of `Packed.Defs`:

* **length / span** — `flatten_length_eq_size` shows a node cell's span is exactly
  its subtree's cell count, so the span is the offset from a node cell to its next
  sibling; `flatten_take_size`/`flatten_drop_size` are that offset split (an O(1)
  index jump with array-backed storage; on the `List` here `List.drop` is linear).
* **round trip** — `decode_flatten` (encode then decode), `flatten_injective`,
  `flattenForest_decodeForest` (decode then encode), and the two-sided
  `decode_eq_some_iff` characterizing the well-formed sequences as the `flatten`
  images.
* **projections** — `flatten_filterMap_token?` and `flatten_filterMap_annotation?`
  recover the existing `NaryTree.tokens` and the pre-order node annotations from
  the flat form.
* **CST/AST adapter** — `flatten_mapAnn` and `decode_map_mapCellAnn`: relabelling
  or erasing the annotation channel commutes with encoding and decoding.
* **binary view** — `decodeBinary_flatten` round-trips a `BinaryTree` through the
  flat form via its n-ary view.
-/

namespace Silmaril.Formats.AnnotatedTree

universe u v w

variable {Ann : Type u} {Tok : Type v} {Ann' : Type w}

namespace NaryTree

theorem flatten_length_eq_size (tree : NaryTree Ann Tok) :
    tree.flatten.length = tree.size :=
  Proofs.Formats.AnnotatedTree.Packed.flatten_length_eq_size tree

theorem flattenForest_length_eq_sizeForest (trees : List (NaryTree Ann Tok)) :
    (NaryTree.flattenForest trees).length = NaryTree.sizeForest trees :=
  Proofs.Formats.AnnotatedTree.Packed.flattenForest_length_eq_sizeForest trees

theorem flatten_take_size (tree : NaryTree Ann Tok) (rest : List (Cell Ann Tok)) :
    (tree.flatten ++ rest).take tree.size = tree.flatten :=
  Proofs.Formats.AnnotatedTree.Packed.flatten_take_size tree rest

theorem flatten_drop_size (tree : NaryTree Ann Tok) (rest : List (Cell Ann Tok)) :
    (tree.flatten ++ rest).drop tree.size = rest :=
  Proofs.Formats.AnnotatedTree.Packed.flatten_drop_size tree rest

theorem flatten_filterMap_token? (tree : NaryTree Ann Tok) :
    tree.flatten.filterMap Cell.token? = tree.tokens :=
  Proofs.Formats.AnnotatedTree.Packed.flatten_filterMap_token? tree

theorem flatten_filterMap_annotation? (tree : NaryTree Ann Tok) :
    tree.flatten.filterMap Cell.annotation? = tree.annotations :=
  Proofs.Formats.AnnotatedTree.Packed.flatten_filterMap_annotation? tree

theorem flatten_mapAnn (f : Ann → Ann') (tree : NaryTree Ann Tok) :
    (tree.mapAnn f).flatten = tree.flatten.map (Cell.mapAnn f) :=
  Proofs.Formats.AnnotatedTree.Packed.flatten_mapAnn f tree

end NaryTree

theorem decodeForest_flatten (tree : NaryTree Ann Tok) :
    decodeForest tree.flatten = some [tree] :=
  Proofs.Formats.AnnotatedTree.Packed.decodeForest_flatten tree

theorem decode_flatten (tree : NaryTree Ann Tok) : decode tree.flatten = some tree :=
  Proofs.Formats.AnnotatedTree.Packed.decode_flatten tree

theorem flatten_injective :
    Function.Injective (NaryTree.flatten : NaryTree Ann Tok → List (Cell Ann Tok)) :=
  Proofs.Formats.AnnotatedTree.Packed.flatten_injective

theorem flattenForest_decodeForest (cells : List (Cell Ann Tok))
    (forest : List (NaryTree Ann Tok)) (h : decodeForest cells = some forest) :
    NaryTree.flattenForest forest = cells :=
  Proofs.Formats.AnnotatedTree.Packed.flattenForest_decodeForest cells forest h

theorem decode_eq_some_iff {cells : List (Cell Ann Tok)} {tree : NaryTree Ann Tok} :
    decode cells = some tree ↔ tree.flatten = cells :=
  Proofs.Formats.AnnotatedTree.Packed.decode_eq_some_iff

theorem decode_map_mapCellAnn (f : Ann → Ann') (tree : NaryTree Ann Tok) :
    decode (tree.flatten.map (Cell.mapAnn f)) = some (tree.mapAnn f) :=
  Proofs.Formats.AnnotatedTree.Packed.decode_map_mapCellAnn f tree

theorem decodeBinary_flatten (tree : BinaryTree Ann Tok) :
    decodeBinary tree.flatten = some tree :=
  Proofs.Formats.AnnotatedTree.Packed.decodeBinary_flatten tree

end Silmaril.Formats.AnnotatedTree
