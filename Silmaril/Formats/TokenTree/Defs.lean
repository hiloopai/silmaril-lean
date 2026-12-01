module

public import Silmaril.Formats.AnnotatedTree.Thms
public import Silmaril.Formats.Tokenization.TokenListLike

/-! # Token-tree projection adapters

Focused adapters between the annotated token trees of
`Silmaril.Formats.AnnotatedTree` and the token-list denotation of
`Silmaril.Formats.Tokenization`.

Two syntaxes are deliberately kept apart from the storage pivots they are often
read out of: an annotated tree is *leaf syntax* whose yield is the left-to-right
list of its token leaves. The projection `AnnotatedTokenTreeLike` exposes that
yield explicitly. We route byte denotation through the yield and the existing
`TokenListLike (List _)` instance instead of declaring a `TokenListLike` instance
on the trees themselves, which would create an instance diamond with the list
projection. -/

@[expose] public section

namespace Silmaril.Formats

open Silmaril.Formats.AnnotatedTree

universe u v w

namespace AnnotatedTree

variable {Ann : Type u} {Ann' : Type w} {Tok : Type v}

namespace BinaryTree

/-- Relabel every annotated node, keeping the tree shape and token leaves fixed. -/
def mapAnnotation (f : Ann → Ann') : BinaryTree Ann Tok → BinaryTree Ann' Tok
  | .token value => .token value
  | .node annotation left right =>
      .node (f annotation) (left.mapAnnotation f) (right.mapAnnotation f)

/-- Erase annotations to the trivial one-point label, keeping shape and yield. -/
def trivialAnnotation (tree : BinaryTree Ann Tok) : BinaryTree Unit Tok :=
  tree.mapAnnotation fun _ => ()

/-- The leftmost token leaf. Total: a binary tree always has a token leaf. -/
def firstToken : BinaryTree Ann Tok → Tok
  | .token value => value
  | .node _ left _ => left.firstToken

/-- The rightmost token leaf. Total: a binary tree always has a token leaf. -/
def lastToken : BinaryTree Ann Tok → Tok
  | .token value => value
  | .node _ _ right => right.lastToken

/-- The boundary pair spanned by an internal node: the last token of the left
subtree and the first token of the right subtree. Total because both token
yields are nonempty. -/
def nodeBoundary (left right : BinaryTree Ann Tok) : Tok × Tok :=
  (left.lastToken, right.firstToken)

/-- Recursively re-annotate every internal node from the full left and right
token yields it spans. A direct way to annotate nodes: each node receives
`f left.tokens right.tokens`, computed from the whole yielded sequences, not just
an endpoint pair. Token leaves are left unchanged. -/
def reannotate (f : List Tok → List Tok → Ann') : BinaryTree Ann Tok → BinaryTree Ann' Tok
  | .token value => .token value
  | .node _ left right =>
      .node (f left.tokens right.tokens) (left.reannotate f) (right.reannotate f)

/-- Endpoint specialization of `reannotate`: annotate each internal node with the
boundary pair of the sequences it spans — the last token on the left and the
first on the right. Total because binary yields are nonempty, so no fallback is
needed (contrast `TokenTree.boundary?`, which is partial on empty yields). -/
def annotateByBoundary : BinaryTree Ann Tok → BinaryTree (Tok × Tok) Tok
  | .token value => .token value
  | .node _ left right =>
      .node (nodeBoundary left right) left.annotateByBoundary right.annotateByBoundary

end BinaryTree

namespace NaryTree

mutual
  /-- Relabel every annotated node, keeping the tree shape and token leaves fixed. -/
  def mapAnnotation (f : Ann → Ann') : NaryTree Ann Tok → NaryTree Ann' Tok
    | .token value => .token value
    | .node annotation children => .node (f annotation) (mapAnnotationForest f children)

  /-- Relabel every tree in an ordered forest. -/
  def mapAnnotationForest (f : Ann → Ann') :
      List (NaryTree Ann Tok) → List (NaryTree Ann' Tok)
    | [] => []
    | tree :: rest => tree.mapAnnotation f :: mapAnnotationForest f rest
end

/-- Erase annotations to the trivial one-point label, keeping shape and yield. -/
def trivialAnnotation (tree : NaryTree Ann Tok) : NaryTree Unit Tok :=
  tree.mapAnnotation fun _ => ()

end NaryTree

end AnnotatedTree

open AnnotatedTree

/-- A representation that projects to an annotated token tree, and hence to a
left-to-right token yield. The projection is explicit to avoid instance diamonds
with the list and kernel-token `TokenListLike` instances. -/
class AnnotatedTokenTreeLike (Rep : Type u) (Ann : outParam (Type w))
    (Tok : outParam (Type v)) where
  /-- Project a representation to its annotated token tree. -/
  toNaryTree : Rep → NaryTree Ann Tok

namespace AnnotatedTokenTreeLike

variable {Rep : Type u} {Ann : Type w} {Tok : Type v}

/-- The representation's token leaves in left-to-right order. -/
def yield [AnnotatedTokenTreeLike Rep Ann Tok] (rep : Rep) : List Tok :=
  (toNaryTree rep).tokens

end AnnotatedTokenTreeLike

namespace AnnotatedTree

variable {Ann : Type u} {Tok : Type v}

/-- Binary trees project through the ordered-pair embedding. -/
instance : AnnotatedTokenTreeLike (BinaryTree Ann Tok) Ann Tok where
  toNaryTree := BinaryTree.toNary

/-- N-ary trees project by identity. -/
instance : AnnotatedTokenTreeLike (NaryTree Ann Tok) Ann Tok where
  toNaryTree := id

end AnnotatedTree

/-! ## Boundary abstractions over yielded sequences

Reusable, proof-oriented relations on the left and right token yields of a split,
independent of any tree. The partial form returns `none` on an empty yield rather
than inventing a fallback token. -/

namespace TokenTree

variable {Tok : Type v}

/-- `a` ends the left yield and `b` begins the right yield. The boundary relation
over whole left/right yielded sequences. -/
def IsBoundary (left right : List Tok) (a b : Tok) : Prop :=
  left.getLast? = some a ∧ right.head? = some b

/-- The optional boundary pair of two yields: the last token of the left and the
first token of the right, or `none` when either yield is empty. -/
def boundary? (left right : List Tok) : Option (Tok × Tok) :=
  match left.getLast?, right.head? with
  | some a, some b => some (a, b)
  | _, _ => none

end TokenTree

/-! ## Byte denotation of tree yields

The byte strings denoted by a tree, obtained by lifting a token family over the
left-to-right yield. Routed through `Tokenization.denote` and the list projection
so the denotation is literally the token-list denotation of the yield. -/

namespace AnnotatedTree

open Silmaril.Formats.Tokenization

variable {Ann : Type u} {Tok : Type v}

/-- Byte denotation of a binary tree: lift the family over its token yield. -/
def BinaryTree.denote (R : Family Tok) (tree : BinaryTree Ann Tok) : Bytes → Prop :=
  Tokenization.denote (Seq := List Tok) R tree.tokens

/-- Byte denotation of an n-ary tree: lift the family over its token yield. -/
def NaryTree.denote (R : Family Tok) (tree : NaryTree Ann Tok) : Bytes → Prop :=
  Tokenization.denote (Seq := List Tok) R tree.tokens

end AnnotatedTree

/-- Byte denotation of any projecting representation, through its token yield. -/
def AnnotatedTokenTreeLike.denote {Rep : Type u} {Ann : Type w} {Tok : Type v}
    [AnnotatedTokenTreeLike Rep Ann Tok] (R : Tokenization.Family Tok) (rep : Rep) :
    Tokenization.Bytes → Prop :=
  Tokenization.denote (Seq := List Tok) R (AnnotatedTokenTreeLike.yield rep)

end Silmaril.Formats
