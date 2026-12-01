module

public import Silmaril.Formats.AnnotatedTree.Defs
public import Init.Data.Fin.Fold
public import Init.Data.List.OfFn

@[expose] public section

/-!
# Annotation-indexed annotated trees

A refinement of `Silmaril.Formats.AnnotatedTree.NaryTree` in which the arity of
every annotated node is *derived from its annotation* by a fixed function
`arity : Ann → Nat`, so a well-formed tree cannot carry the wrong number of
children by construction. Children are indexed by `Fin (arity a)` and therefore
ordered. Token leaves stay a separate constructor, so a zero-arity annotated
node (`arity a = 0`) is a genuine leaf that remains distinct from a token leaf.

This submodule is deliberately independent of the explicit `NaryTree`/
`BinaryTree` development: it adds a new `Indexed` namespace and bridges to
`NaryTree` through an embedding and a checked inverse, without editing the
existing modules or introducing class instances.
-/

namespace Silmaril.Formats.AnnotatedTree.Indexed

open Silmaril.Formats.AnnotatedTree

universe u v w

variable {Ann : Type u} {Tok : Type v}

/-- An ordered tree whose annotated nodes carry exactly `arity a` children,
indexed by `Fin (arity a)`, alongside distinct token leaves. A node with
`arity a = 0` is a leaf that is still distinct from a `token` leaf. -/
inductive ATree (arity : Ann → Nat) (Tok : Type v) where
  | token (value : Tok)
  | node (annotation : Ann) (children : Fin (arity annotation) → ATree arity Tok)

/-- A split presentation of an annotation-indexed tree: token leaves, zero-arity
annotations as a dedicated leaf (subtype `{a // arity a = 0}`) and positive-arity
annotations as a separate node (subtype `{a // 0 < arity a}`) carrying children.
This makes the "leaf vs. branch" distinction a matter of the constructor rather
than of the numeric arity. -/
inductive SplitTree (arity : Ann → Nat) (Tok : Type v) where
  | token (value : Tok)
  | zeroLeaf (annotation : {a : Ann // arity a = 0})
  | posNode (annotation : {a : Ann // 0 < arity a})
      (children : Fin (arity annotation.val) → SplitTree arity Tok)

namespace ATree

variable {arity : Ann → Nat}

/-- The root annotation paired with its (annotation-derived) arity, or `none` at
a token leaf. A zero-arity node gives `some (a, 0)`, distinct from a token leaf's
`none`. -/
def annotationArity : ATree arity Tok → Option (Ann × Nat)
  | .token _ => none
  | .node a _ => some (a, arity a)

/-- List the tree's tokens from left to right, followed by the given suffix. -/
def tokensAppend : ATree arity Tok → List Tok → List Tok
  | .token value, suffix => value :: suffix
  | .node a ch, suffix => Fin.foldr (arity a) (fun i acc => tokensAppend (ch i) acc) suffix

/-- The tree's token leaves in left-to-right order. -/
def tokens (tree : ATree arity Tok) : List Tok := tree.tokensAppend []

/-- The number of token leaves. A zero-arity annotated node contributes zero. -/
def tokenCount : ATree arity Tok → Nat
  | .token _ => 1
  | .node a ch => Fin.foldr (arity a) (fun i acc => tokenCount (ch i) + acc) 0

/-- Embed into the explicit `NaryTree`, forgetting the arity index by listing the
ordered children. -/
def toNary : ATree arity Tok → NaryTree Ann Tok
  | .token value => .token value
  | .node a ch => .node a (List.ofFn (fun i => toNary (ch i)))

/-- Rebuild the arity-indexed children-first split presentation. A node is routed
to `zeroLeaf` or `posNode` according to whether its arity vanishes. -/
def toSplit : ATree arity Tok → SplitTree arity Tok
  | .token value => .token value
  | .node a ch =>
      if h : arity a = 0 then .zeroLeaf ⟨a, h⟩
      else .posNode ⟨a, Nat.pos_of_ne_zero h⟩ (fun i => toSplit (ch i))

end ATree

namespace SplitTree

variable {arity : Ann → Nat}

/-- Collapse the split presentation back into an `ATree`. The zero-arity leaf
becomes an annotated node with the (necessarily empty) child family. -/
def toATree : SplitTree arity Tok → ATree arity Tok
  | .token value => .token value
  | .zeroLeaf a => .node a.val (fun i => (Fin.cast a.property i).elim0)
  | .posNode a ch => .node a.val (fun i => toATree (ch i))

/-- Token leaves of a split tree, defined through its `ATree` image. -/
def tokens (s : SplitTree arity Tok) : List Tok := s.toATree.tokens

/-- Token-leaf count of a split tree, defined through its `ATree` image. -/
def tokenCount (s : SplitTree arity Tok) : Nat := s.toATree.tokenCount

end SplitTree

/-- The annotation type that absorbs tokens as extra zero-arity annotations. -/
abbrev WithToken (Ann : Type u) (Tok : Type v) : Type (max u v) := Ann ⊕ Tok

/-- Arity on the token-absorbing annotation type: original annotations keep their
arity, while absorbed tokens become zero-arity annotations. -/
def withTokenArity (arity : Ann → Nat) : WithToken Ann Tok → Nat :=
  Sum.elim arity (fun _ => 0)

namespace ATree

variable {arity : Ann → Nat}

/-- Embed a token-carrying tree into a *tokenless* tree (one with `Tok = Empty`,
so it has no token-leaf constructor occurrences) over the token-absorbing
annotation type. Each token becomes a zero-arity annotation `Sum.inr`. -/
def toTokenless : ATree arity Tok → ATree (withTokenArity (Tok := Tok) arity) Empty
  | .token value => .node (Sum.inr value) (fun i => i.elim0)
  | .node a ch => .node (Sum.inl a) (fun i => toTokenless (ch i))

/-- Read the token sequence back out of a tokenless sum-annotated tree, appending
the given suffix: `Sum.inr` leaves yield their token, `Sum.inl` nodes recurse. -/
def sumYieldAppend :
    ATree (withTokenArity (Tok := Tok) arity) Empty → List Tok → List Tok
  | .node (Sum.inl a) ch, suffix =>
      Fin.foldr (arity a) (fun i acc => sumYieldAppend (ch i) acc) suffix
  | .node (Sum.inr value) _, suffix => value :: suffix

/-- The token sequence recovered from a tokenless sum-annotated tree. -/
def sumYield (t : ATree (withTokenArity (Tok := Tok) arity) Empty) : List Tok :=
  sumYieldAppend t []

/-- Inverse of `toTokenless`: recover the token-carrying tree from a tokenless
sum-annotated one. An `Sum.inr` annotation (necessarily zero-arity, hence a leaf)
becomes a token leaf; an `Sum.inl a` annotation keeps `a` and its child indices.
`Empty` rules out the `token` constructor in the source. -/
def fromTokenless : ATree (withTokenArity (Tok := Tok) arity) Empty → ATree arity Tok
  | .token value => value.elim
  | .node (Sum.inl a) ch => .node a (fun i => fromTokenless (ch i))
  | .node (Sum.inr value) _ => .token value

end ATree

mutual
  /-- Checked inverse of `ATree.toNary`: rebuild an arity-indexed tree from an
  explicit `NaryTree`, succeeding exactly when every annotated node has
  `arity annotation` children. -/
  def ofNary? {arity : Ann → Nat} : NaryTree Ann Tok → Option (ATree arity Tok)
    | .token value => some (.token value)
    | .node a children =>
        match ofNaryForest? children with
        | none => none
        | some cs =>
            if h : cs.length = arity a then
              some (.node a (fun i => cs[Fin.cast h.symm i]))
            else none

  /-- Forest companion of `ofNary?`: rebuild a list of children, failing if any
  child fails. -/
  def ofNaryForest? {arity : Ann → Nat} :
      List (NaryTree Ann Tok) → Option (List (ATree arity Tok))
    | [] => some []
    | t :: rest =>
        match ofNary? (arity := arity) t with
        | none => none
        | some t' =>
            match ofNaryForest? rest with
            | none => none
            | some rest' => some (t' :: rest')
end

end Silmaril.Formats.AnnotatedTree.Indexed
