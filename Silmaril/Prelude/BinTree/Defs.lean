module

public import Init.Data.List.Basic
public import Init.Data.Nat.Log2
import Init.Omega

/-! # Binary trees: plain, annotated and left-balanced

* `BinTree α`: values at the leaves only. `fold` is its recursor in algebra form; `foldRoot`
  evaluates the top node with a separate *root stage* (used when the root of a computation is
  observed differently from inner nodes, as BLAKE3 does with its ROOT flag).
* `ATree ν α`: the same shape with an annotation `ν` on every internal node (cached metadata such
  as sizes or offsets). `forget` drops the annotations; `BinTree.annotate` computes them from a
  leaf measure.
* Left-balanced trees: a node with `k > 1` leaves has `leftLeaves k`, the largest power of two
  strictly below `k`, on the left. This is the shape of BLAKE3 hash trees and of the canonical
  `KBytes` page trees (`KBytes.leftLeaves` is the same function). `BinTree.LeftBalanced` is the
  predicate, `BinTree.balanced` the constructor, and `LBTree α n` the leaf-count-indexed family
  whose terms are exactly the left-balanced trees with `n` leaves.

The theorems are in `Silmaril.Prelude.BinTree.Thms`.
-/

@[expose] public section

namespace Silmaril

universe u v w

/-- A binary tree with values at its leaves. -/
inductive BinTree (α : Type u) where
  | leaf (value : α)
  | node (left right : BinTree α)
  deriving Repr, DecidableEq

namespace BinTree

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Bottom-up evaluation with a leaf function and a node combiner. -/
def fold (leaf : α → β) (node : β → β → β) : BinTree α → β
  | .leaf value => leaf value
  | .node left right => node (left.fold leaf node) (right.fold leaf node)

/-- Evaluate the subtrees with `fold`, then the top node with a separate root stage. -/
def foldRoot (leafRoot : α → γ) (nodeRoot : β → β → γ) (leaf : α → β) (node : β → β → β) :
    BinTree α → γ
  | .leaf value => leafRoot value
  | .node left right => nodeRoot (left.fold leaf node) (right.fold leaf node)

def map (f : α → β) : BinTree α → BinTree β
  | .leaf value => .leaf (f value)
  | .node left right => .node (left.map f) (right.map f)

/-- The leaves, left to right. -/
def leaves : BinTree α → List α
  | .leaf value => [value]
  | .node left right => left.leaves ++ right.leaves

def leafCount : BinTree α → Nat
  | .leaf _ => 1
  | .node left right => left.leafCount + right.leafCount

/-- The leaf count of the left subtree of a left-balanced tree with `k ≥ 2` leaves: the largest
power of two strictly below `k`. -/
def leftLeaves (k : Nat) : Nat := 2 ^ Nat.log2 (k - 1)

theorem leftLeaves_pos (k : Nat) : 0 < leftLeaves k := Nat.two_pow_pos _

theorem leftLeaves_lt {k : Nat} (many : 1 < k) : leftLeaves k < k :=
  Nat.lt_of_le_of_lt (Nat.log2_self_le (by omega)) (by omega)

/-- Every node puts the largest power of two strictly below its leaf count on the left. -/
def LeftBalanced : BinTree α → Prop
  | .leaf _ => True
  | .node left right => left.leafCount = leftLeaves (left.leafCount + right.leafCount) ∧
      left.LeftBalanced ∧ right.LeftBalanced

/-- The left-balanced tree with leaves `f offset, …, f (offset + n - 1)`; for `n ≤ 1` it is the
single leaf `f offset`. -/
def balanced (f : Nat → α) (n : Nat) (offset : Nat := 0) : BinTree α :=
  if _many : 1 < n then
    .node (balanced f (leftLeaves n) offset) (balanced f (n - leftLeaves n) (offset + leftLeaves n))
  else .leaf (f offset)
termination_by n
decreasing_by all_goals (have := leftLeaves_pos n; have := leftLeaves_lt (k := n) (by omega); omega)

end BinTree

/-- A binary tree with values at its leaves and an annotation on every internal node. -/
inductive ATree (ν : Type u) (α : Type v) where
  | leaf (value : α)
  | node (ann : ν) (left right : ATree ν α)
  deriving Repr, DecidableEq

namespace ATree

variable {ν : Type u} {μ : Type u} {α : Type v} {β : Type v} {γ : Type w}

/-- Drop the annotations. -/
def forget : ATree ν α → BinTree α
  | .leaf value => .leaf value
  | .node _ left right => .node left.forget right.forget

/-- Bottom-up evaluation; the node combiner sees the node's annotation. -/
def fold (leaf : α → γ) (node : ν → γ → γ → γ) : ATree ν α → γ
  | .leaf value => leaf value
  | .node ann left right => node ann (left.fold leaf node) (right.fold leaf node)

def mapLeaves (f : α → β) : ATree ν α → ATree ν β
  | .leaf value => .leaf (f value)
  | .node ann left right => .node ann (left.mapLeaves f) (right.mapLeaves f)

def mapAnn (f : ν → μ) : ATree ν α → ATree μ α
  | .leaf value => .leaf value
  | .node ann left right => .node (f ann) (left.mapAnn f) (right.mapAnn f)

def leaves (tree : ATree ν α) : List α := tree.forget.leaves

/-- Every annotation is the combined measure of its subtree. -/
def Measured (measure : α → ν) (combine : ν → ν → ν) : ATree ν α → Prop
  | .leaf _ => True
  | .node ann left right =>
    ann = combine (left.forget.fold measure combine) (right.forget.fold measure combine) ∧
      left.Measured measure combine ∧ right.Measured measure combine

end ATree

/-- Annotate every node with the combined measure of its subtree. -/
def BinTree.annotate {α : Type v} {ν : Type u} (measure : α → ν) (combine : ν → ν → ν) :
    BinTree α → ATree ν α
  | .leaf value => .leaf value
  | .node left right =>
    .node (combine (left.fold measure combine) (right.fold measure combine))
      (left.annotate measure combine) (right.annotate measure combine)

/-- Left-balanced trees with exactly `n` leaves. Every such tree is determined by its leaves
(`LBTree.ext_leaves`), and `toBinTree` is `LeftBalanced` with `n` leaves. -/
inductive LBTree (α : Type u) : Nat → Type u where
  | leaf (value : α) : LBTree α 1
  | node {n : Nat} (many : 1 < n) (left : LBTree α (BinTree.leftLeaves n))
      (right : LBTree α (n - BinTree.leftLeaves n)) : LBTree α n

namespace LBTree

variable {α : Type u} {β : Type v}

def toBinTree {n : Nat} : LBTree α n → BinTree α
  | .leaf value => .leaf value
  | .node _ left right => .node left.toBinTree right.toBinTree

def leaves {n : Nat} (tree : LBTree α n) : List α := tree.toBinTree.leaves

def map (f : α → β) {n : Nat} : LBTree α n → LBTree β n
  | .leaf value => .leaf (f value)
  | .node many left right => .node many (left.map f) (right.map f)

/-- The tree with leaves `f offset, …, f (offset + n - 1)`. -/
def ofFn (f : Nat → α) : (n : Nat) → 0 < n → (offset : Nat) → LBTree α n
  | 0, positive, _ => absurd positive (by decide)
  | 1, _, offset => .leaf (f offset)
  | n + 2, _, offset =>
    .node (by omega) (ofFn f (BinTree.leftLeaves (n + 2)) (BinTree.leftLeaves_pos _) offset)
      (ofFn f (n + 2 - BinTree.leftLeaves (n + 2))
        (by have := BinTree.leftLeaves_lt (k := n + 2) (by omega); omega)
        (offset + BinTree.leftLeaves (n + 2)))
termination_by n => n
decreasing_by
  · exact BinTree.leftLeaves_lt (by omega)
  · have := BinTree.leftLeaves_pos (n + 2); omega

end LBTree

end Silmaril
