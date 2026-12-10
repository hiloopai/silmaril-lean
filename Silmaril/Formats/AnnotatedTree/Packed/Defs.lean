module

public import Silmaril.Formats.AnnotatedTree.Defs

/-!
# Packed, pre-order node sequences

A concrete, flat representation of the annotated trees of
[`Silmaril.Formats.AnnotatedTree`](../Defs.lean). It is the idea of Araq's
*"S-expressions, the nimrod way"* (<https://nim-lang.org/araq/sexpressions.html>):
rather than a heap of pointer nodes, store the whole tree as one linear sequence
of `Cell`s in pre-order, and give every interior node a **span** field — the
number of cells its subtree occupies, this cell included. The span is the offset
from a node cell to its next sibling, so with array-backed storage a reader skips
a subtree by advancing the index (a single addition, O(1)). This file keeps that
storage idea; it makes no claim that any concrete Lisp/Nim dialect is reproduced.
The sequences here are Lean `List`s, so the offset split `flatten_drop_size` is
`List.drop`, which is itself linear in the offset — the span is the random-access
*index*, not an O(1) list operation.

Reading it as S-expressions: take `Tok` to be the atoms and `Ann` to be the node
tag (or source span), so a packed sequence is a tagged S-expression serialized
pre-order with subtree lengths.

## What is here

* `Cell`, `flatten`/`flattenForest`: the pre-order encoding. The root cell's span
  is exactly the subtree's cell count (`size`), i.e. the offset to the next
  sibling (`flatten_drop_size`; `List.drop` is linear, the offset is the index).
* `decodeForest`/`decode`: the partial inverse, parsing a sequence back into a
  forest or a single tree by following spans.
* `mapCellAnn`/`eraseCell` and `NaryTree.mapAnn`/`eraseAnn`: the tagged/untagged
  (CST/AST) adapter, erasing or relabelling the annotation channel.
* `Cell.token?`/`annotation?`: the token and annotation (span) projections.

The flat↔tree relation is **not** an isomorphism: `flatten` is injective but not
surjective, and `decode` is partial — a sequence with a span that overshoots the
list, a leftover tail, or more than one root is rejected. `Packed.Thms`
characterizes the image (`decode_eq_some_iff`), so the well-formed sequences are
exactly the `flatten` images.

This file imports only the annotated-tree core, by design. A thin witness relating
the packed form to the generic syntax-relation lane (`Silmaril.Formats.SyntaxRel.*`
over `Tokenization.Family`/`lift`, pending in `#6673`) is deferred to a later leaf
module and must not be imported here; see
[docs/projects/formats/packed-node-sequences.md](../../../../docs/projects/formats/packed-node-sequences.md).

New definitions (no source).
-/

@[expose] public section

namespace Silmaril.Formats.AnnotatedTree

universe u v w

variable {Ann : Type u} {Tok : Type v} {Ann' : Type w}

/-- One cell of a packed, pre-order node sequence. `token` is a leaf; `node ann
span` opens an annotated interior node whose whole pre-order encoding, this cell
included, occupies `span` cells (so `span ≥ 1`, and its children fill the next
`span - 1` cells). -/
inductive Cell (Ann : Type u) (Tok : Type v) where
  | token (value : Tok)
  | node (annotation : Ann) (span : Nat)
  deriving Repr, DecidableEq

namespace Cell

/-- Relabel the annotation of a node cell; a token cell is unchanged. -/
def mapAnn (f : Ann → Ann') : Cell Ann Tok → Cell Ann' Tok
  | .token value => .token value
  | .node annotation span => .node (f annotation) span

/-- The token projection: the leaf value of a token cell. -/
def token? : Cell Ann Tok → Option Tok
  | .token value => some value
  | .node _ _ => none

/-- The annotation projection: the annotation of a node cell. -/
def annotation? : Cell Ann Tok → Option Ann
  | .token _ => none
  | .node annotation _ => some annotation

end Cell

namespace NaryTree

/-- Relabel every node annotation. -/
def mapAnn (f : Ann → Ann') : NaryTree Ann Tok → NaryTree Ann' Tok
  | .token value => .token value
  | .node annotation children => .node (f annotation) (children.map (mapAnn f))

/-- Erase the annotation channel, keeping the shape and tokens: the AST of a CST. -/
def eraseAnn (tree : NaryTree Ann Tok) : NaryTree Unit Tok := tree.mapAnn fun _ => ()

mutual
/-- The number of packed cells of a tree: one per node and one per token leaf. -/
def size : NaryTree Ann Tok → Nat
  | .token _ => 1
  | .node _ children => 1 + sizeForest children
/-- The total number of packed cells of a forest. -/
def sizeForest : List (NaryTree Ann Tok) → Nat
  | [] => 0
  | tree :: rest => tree.size + sizeForest rest
end

mutual
/-- The node annotations of a tree in pre-order: the CST's span projection. -/
def annotations : NaryTree Ann Tok → List Ann
  | .token _ => []
  | .node annotation children => annotation :: annotationsForest children
/-- The node annotations of a forest in pre-order. -/
def annotationsForest : List (NaryTree Ann Tok) → List Ann
  | [] => []
  | tree :: rest => tree.annotations ++ annotationsForest rest
end

mutual
/-- **The packed pre-order encoding.** An interior node is one `Cell.node` whose
span is its subtree's cell count, followed by the packed children. -/
def flatten : NaryTree Ann Tok → List (Cell Ann Tok)
  | .token value => [.token value]
  | .node annotation children =>
      .node annotation (1 + (flattenForest children).length) :: flattenForest children
/-- The packed pre-order encoding of a forest: the children's encodings, concatenated. -/
def flattenForest : List (NaryTree Ann Tok) → List (Cell Ann Tok)
  | [] => []
  | tree :: rest => tree.flatten ++ flattenForest rest
end

end NaryTree

/-- **Decode a packed sequence into a forest** by following spans. A `node ann
span` cell reads its subtree from the next `span - 1` cells and continues with the
rest. A node cell is only accepted when its span is positive and its subtree fits
in the remaining cells (`span ≤ rest.length + 1`): a span of `0`, or one that
overshoots the sequence, is rejected rather than silently clamped, so decoding is
a two-sided inverse of `flatten` on its image. -/
def decodeForest : List (Cell Ann Tok) → Option (List (NaryTree Ann Tok))
  | [] => some []
  | .token value :: rest => (decodeForest rest).map (NaryTree.token value :: ·)
  | .node annotation span :: rest =>
      if 0 < span ∧ span ≤ rest.length + 1 then
        match decodeForest (rest.take (span - 1)), decodeForest (rest.drop (span - 1)) with
        | some children, some siblings => some (NaryTree.node annotation children :: siblings)
        | _, _ => none
      else none
  termination_by cells => cells.length
  decreasing_by
    · exact Nat.lt_succ_of_le (Nat.le_refl _)
    · calc (rest.take (span - 1)).length ≤ rest.length := by
            rw [List.length_take]; exact Nat.min_le_right _ _
          _ < rest.length + 1 := Nat.lt_succ_self _
    · calc (rest.drop (span - 1)).length ≤ rest.length := by
            rw [List.length_drop]; exact Nat.sub_le _ _
          _ < rest.length + 1 := Nat.lt_succ_self _

/-- **Decode a packed sequence into a single tree**: the whole sequence must be
one well-formed subtree with no leftover cells. -/
def decode (cells : List (Cell Ann Tok)) : Option (NaryTree Ann Tok) :=
  match decodeForest cells with
  | some [tree] => some tree
  | _ => none

/-- The packed encoding of a binary tree, through its n-ary view. -/
def BinaryTree.flatten (tree : BinaryTree Ann Tok) : List (Cell Ann Tok) :=
  tree.toNary.flatten

/-- Decode a packed sequence as a binary tree: decode it, then require every
annotated node to have exactly two children. -/
def decodeBinary (cells : List (Cell Ann Tok)) : Option (BinaryTree Ann Tok) :=
  (decode cells).bind NaryTree.toBinary?

end Silmaril.Formats.AnnotatedTree
