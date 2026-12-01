module

import Silmaril.Formats.TokenTree.Thms

namespace Silmaril.Formats.TokenTree.Tests

open Silmaril.Formats
open Silmaril.Formats.AnnotatedTree

/-- A small binary tree `((a b) c)` with trivial annotations. -/
private def tree : BinaryTree Unit Char :=
  .node () (.node () (.token 'a') (.token 'b')) (.token 'c')

/-- Yield is the in-order list of token leaves. -/
example : tree.tokens = ['a', 'b', 'c'] := rfl

/-- The projection API agrees with the explicit binary yield. -/
example : AnnotatedTokenTreeLike.yield tree = ['a', 'b', 'c'] := rfl

/-- Leftmost and rightmost leaves. -/
example : tree.firstToken = 'a' := rfl
example : tree.lastToken = 'c' := rfl

/-- The top node's boundary is its left subtree's last token meeting the right's first. -/
example :
    (match tree with
      | .node _ l r => TokenTree.boundary? l.tokens r.tokens
      | _ => none) = some ('b', 'c') := rfl

/-- Trivial annotation keeps the yield. -/
example : tree.trivialAnnotation.tokens = tree.tokens := rfl

/-- `annotateByBoundary` labels every node with its spanned endpoint pair. -/
example :
    tree.annotateByBoundary =
      .node ('b', 'c') (.node ('a', 'b') (.token 'a') (.token 'b')) (.token 'c') := rfl

/-- The re-annotation preserves the yield. -/
example : tree.annotateByBoundary.tokens = ['a', 'b', 'c'] := rfl

/-- `reannotate` derives each node's label from its full left/right yields. -/
example :
    tree.reannotate (fun l r => (l.length, r.length)) =
      .node (2, 1) (.node (1, 1) (.token 'a') (.token 'b')) (.token 'c') := rfl

/-- A zero-arity n-ary node yields nothing: the partial, empty case. -/
example : (NaryTree.node (0 : Nat) [] : NaryTree Nat Char).tokens = [] := rfl

/-- The optional boundary has no fallback on an empty left yield. -/
example : TokenTree.boundary? ([] : List Char) ['x'] = none := rfl

end Silmaril.Formats.TokenTree.Tests
