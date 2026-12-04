module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Interval.Defs

/-! # Finite disjoint tagged scopes

`TaggedScope` is a small semantic reference for a finite family of positive, tagged
absolute spans.  Its leaves are stored in declaration order, while `lookup` scans
that list and therefore needs no ordering or equality decision on tags.
-/

@[expose] public section

namespace Silmaril.SegmentMap

open Silmaril.PossibleString

universe u

variable {Tag : Type u}

/-- A positive absolute span carrying an arbitrary owner tag. -/
structure Leaf (Tag : Type u) where
  tag : Tag
  span : Span.Absolute
  positive : 0 < span.length

/-- The half-open scope covered by a leaf. -/
def Leaf.scope (leaf : Leaf Tag) : Footprint :=
  Footprint.ofInterval (Interval.ofAbsolute leaf.span)

/-- An address lies in a leaf's half-open span. -/
def Leaf.covers (leaf : Leaf Tag) (address : Nat) : Prop :=
  leaf.span.start ≤ address ∧ address < leaf.span.stop

instance (leaf : Leaf Tag) (address : Nat) : Decidable (leaf.covers address) :=
  inferInstanceAs (Decidable (leaf.span.start ≤ address ∧ address < leaf.span.stop))

/-- The union of a list of footprints. -/
def union : List Footprint → Footprint
  | [] => ⊥
  | footprint :: footprints => footprint ⊔ union footprints

/-- A finite list of positive tagged spans whose scopes are pairwise disjoint. -/
structure TaggedScope (Tag : Type u) where
  leaves : List (Leaf Tag)
  disjoint : leaves.Pairwise (fun left right => Disjoint left.scope right.scope)

namespace TaggedScope

/-- The footprint covered by all declared leaves. -/
def scope (table : TaggedScope Tag) : Footprint :=
  union (table.leaves.map Leaf.scope)

/-- Scan declaration order for the first leaf covering an address. -/
def scan (address : Nat) : List (Leaf Tag) → Option (Leaf Tag)
  | [] => none
  | leaf :: leaves => if leaf.covers address then some leaf else scan address leaves

/-- Return the first declared leaf covering an address. -/
def lookup (table : TaggedScope Tag) (address : Nat) : Option (Leaf Tag) :=
  scan address table.leaves

end TaggedScope

end Silmaril.SegmentMap
