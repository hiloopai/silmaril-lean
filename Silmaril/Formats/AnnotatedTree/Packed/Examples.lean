module

public import Silmaril.Formats.AnnotatedTree.Packed.Thms

/-!
# Packed node sequences: checked examples

Concrete pre-order encodings and round trips, and the explicit non-isomorphism:
an oversized span is **rejected**, not clamped, so the flat↔tree relation is a
bijection only onto the well-formed (`flatten`-image) sequences.

Here annotations are `Nat` tags and tokens are `Nat`.
-/

@[expose] public section

namespace Silmaril.Formats.AnnotatedTree.Packed.Examples

open Silmaril.Formats.AnnotatedTree

/-- A small tree: tag `0` over a token, a one-child subtree, and a token. -/
def sample : NaryTree Nat Nat :=
  .node 0 [.token 10, .node 1 [.token 20], .token 30]

/-- The pre-order packed form: each `node` cell carries the cell count of its
whole subtree. The root spans all five cells; the inner `node 1` spans two. -/
example : sample.flatten =
    [.node 0 5, .token 10, .node 1 2, .token 20, .token 30] := rfl

/-- The root span equals the tree's cell count. -/
example : sample.size = 5 := rfl

/-- Encoding then decoding is the identity. -/
example : decode sample.flatten = some sample := decode_flatten sample

/-- The token projection recovers the leaves left to right. -/
example : sample.flatten.filterMap Cell.token? = [10, 20, 30] := rfl

/-- The annotation projection recovers the node tags in pre-order. -/
example : sample.flatten.filterMap Cell.annotation? = [0, 1] := rfl

/-- The canonical single-cell encoding of a childless node decodes. -/
example : decode [Cell.node (7 : Nat) 1] = some (NaryTree.node 7 ([] : List (NaryTree Nat Nat))) := by
  rw [decode_eq_some_iff]; rfl

/-- A node cell whose span overshoots the sequence is rejected, rather than being
clamped to the childless node it would otherwise read: the flat form is not in
bijection with arbitrary cell lists. -/
example : decode [Cell.node (7 : Nat) 9] ≠ some (NaryTree.node 7 ([] : List (NaryTree Nat Nat))) := by
  rw [ne_eq, decode_eq_some_iff]; decide

/-- A binary tree round-trips through its n-ary and flat views. -/
example : decodeBinary (BinaryTree.node 0 (.token 1) (.token 2)).flatten =
    some (BinaryTree.node 0 (.token 1) (.token 2)) :=
  decodeBinary_flatten _

end Silmaril.Formats.AnnotatedTree.Packed.Examples
