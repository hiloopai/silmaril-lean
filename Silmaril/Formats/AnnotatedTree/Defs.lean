module

public import Init.Data.List.Basic

@[expose] public section

namespace Silmaril.Formats.AnnotatedTree

universe u v

/-- An ordered tree with binary annotated nodes and distinct token leaves. -/
inductive BinaryTree (Ann : Type u) (Tok : Type v) where
  | token (value : Tok)
  | node (annotation : Ann) (left right : BinaryTree Ann Tok)
deriving Repr

/-- An ordered tree with annotated nodes of any arity and distinct token leaves.
An annotated node with an empty child list has arity zero. -/
inductive NaryTree (Ann : Type u) (Tok : Type v) where
  | token (value : Tok)
  | node (annotation : Ann) (children : List (NaryTree Ann Tok))
deriving Repr

variable {Ann : Type u} {Tok : Type v}

namespace BinaryTree

/-- The root annotation and its arity, when the root is an annotated node. -/
def annotationArity : BinaryTree Ann Tok → Option (Ann × Nat)
  | .token _ => none
  | .node annotation _ _ => some (annotation, 2)

/-- List the tree's tokens from left to right followed by the given suffix. -/
def tokensAppend : BinaryTree Ann Tok → List Tok → List Tok
  | .token value, suffix => value :: suffix
  | .node _ left right, suffix => left.tokensAppend (right.tokensAppend suffix)

/-- The tree's token leaves in left-to-right order. -/
def tokens (tree : BinaryTree Ann Tok) : List Tok := tree.tokensAppend []

/-- The number of token leaves. -/
def tokenCount : BinaryTree Ann Tok → Nat
  | .token _ => 1
  | .node _ left right => left.tokenCount + right.tokenCount

/-- Embed a binary tree using an ordered pair of children at each annotated node. -/
def toNary : BinaryTree Ann Tok → NaryTree Ann Tok
  | .token value => .token value
  | .node annotation left right => .node annotation [left.toNary, right.toNary]

end BinaryTree

namespace NaryTree

/-- The root annotation and its arity, when the root is an annotated node. A
zero-arity node gives `some (annotation, 0)` and a token leaf gives `none`. -/
def annotationArity : NaryTree Ann Tok → Option (Ann × Nat)
  | .token _ => none
  | .node annotation children => some (annotation, children.length)

mutual
  /-- List the tree's tokens from left to right followed by the given suffix. -/
  def tokensAppend : NaryTree Ann Tok → List Tok → List Tok
    | .token value, suffix => value :: suffix
    | .node _ children, suffix => tokensForestAppend children suffix

  /-- List the tokens of an ordered list of trees followed by the given suffix. -/
  def tokensForestAppend : List (NaryTree Ann Tok) → List Tok → List Tok
    | [], suffix => suffix
    | tree :: rest, suffix => tree.tokensAppend (tokensForestAppend rest suffix)
end

/-- The tree's token leaves in left-to-right order. -/
def tokens (tree : NaryTree Ann Tok) : List Tok := tree.tokensAppend []

mutual
  /-- The number of token leaves. A zero-arity annotated node contributes zero. -/
  def tokenCount : NaryTree Ann Tok → Nat
    | .token _ => 1
    | .node _ children => tokenCountForest children

  /-- The total number of token leaves in a list of trees. -/
  def tokenCountForest : List (NaryTree Ann Tok) → Nat
    | [] => 0
    | tree :: rest => tree.tokenCount + tokenCountForest rest
end

/-- Recover a binary tree exactly when every annotated node has two children. -/
def toBinary? : NaryTree Ann Tok → Option (BinaryTree Ann Tok)
  | .token value => some (.token value)
  | .node annotation [left, right] => do
      let leftTree ← left.toBinary?
      let rightTree ← right.toBinary?
      pure (.node annotation leftTree rightTree)
  | .node _ _ => none

end NaryTree

end Silmaril.Formats.AnnotatedTree
