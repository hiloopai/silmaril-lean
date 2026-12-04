module

public import Silmaril.Prelude.BinTree.Defs
public import Silmaril.Prelude.SegmentMap.TaggedScope.Defs

/-! # Balanced lookup trees for tagged scopes

`Tree` is constructed only from an already validated `TaggedScope`. Its leaves are
sorted by span start and placed in the canonical left-balanced shape. Internal
annotations cache the greatest exclusive end in the subtree.
-/

@[expose] public section

namespace Silmaril.SegmentMap

open Silmaril.Footprint Silmaril.Interval

universe u

variable {Tag : Type u}

namespace TaggedScope

namespace Tree

def sorted (table : TaggedScope Tag) : List (Leaf Tag) :=
  table.leaves.mergeSort (fun left right => left.span.start ≤ right.span.start)

def materialize : List (Leaf Tag) → Leaf Tag → Nat → Leaf Tag
  | [], fallback, _ => fallback
  | head :: _, _, 0 => head
  | _ :: tail, fallback, index + 1 => materialize tail fallback index

/-- The cache carried by a tree node is the greatest exclusive end below it. -/
def measure (leaf : Leaf Tag) : Nat := leaf.span.stop

def combine (left right : Nat) : Nat := max left right

def maxStop : ATree Nat (Leaf Tag) → Nat
  | .leaf leaf => measure leaf
  | .node cached _ _ => cached

def lookupATree (address : Nat) : ATree Nat (Leaf Tag) → Option (Leaf Tag)
  | .leaf leaf => if leaf.covers address then some leaf else none
  | .node _ left right =>
      if address < maxStop left then lookupATree address left else lookupATree address right

def build (table : TaggedScope Tag) : Option (ATree Nat (Leaf Tag)) :=
  match sorted table with
  | [] => none
  | fallback :: rest =>
      let leaves := fallback :: rest
      some ((BinTree.balanced (materialize leaves fallback) leaves.length).annotate measure combine)

/-- A canonical balanced tree for a finite validated tagged scope. -/
structure View (Tag : Type u) where
  source : TaggedScope Tag
  data : Option (ATree Nat (Leaf Tag))
  valid : data = build source

/-- Build a lookup tree from a validated tagged scope. -/
def ofTaggedScope (table : TaggedScope Tag) : View Tag :=
  ⟨table, build table, rfl⟩

namespace View

def lookup (tree : View Tag) (address : Nat) : Option (Leaf Tag) :=
  tree.data.map (lookupATree address) |>.join

def dataScope : Option (ATree Nat (Leaf Tag)) → Footprint
  | none => ⊥
  | some tree => union (tree.leaves.map Leaf.scope)

def scope (tree : View Tag) : Footprint := dataScope tree.data

def flattenedLeaves (tree : View Tag) : List (Leaf Tag) :=
  match tree.data with
  | none => []
  | some tree => tree.leaves

end View

end Tree

end TaggedScope

end Silmaril.SegmentMap
