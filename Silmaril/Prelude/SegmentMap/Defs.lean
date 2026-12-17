module

public import Silmaril.Prelude.Segment.Defs

@[expose] public section

namespace Silmaril.PossibleString

universe u
variable {α : Type u}

/-- Two segments are disjoint when their occupied intervals do not overlap. -/
def Disjoint (a b : Segment α) : Prop :=
  ∀ i, i ∈ a.segmentSupport → i ∉ b.segmentSupport

/-- A list of segments has pairwise disjoint occupied intervals. -/
def PairwiseDisjoint (segments : List (Segment α)) : Prop :=
  List.Pairwise Disjoint segments

/-- A list is separated when every later segment begins after an earlier one ends. -/
def Separated (segments : List (Segment α)) : Prop :=
  List.Pairwise (fun a b => a.start + a.len < b.start) segments

/-- A finite map of disjoint exact segments. Adjacent segments are allowed. -/
structure SegmentMap (α : Type u) where
  segments : List (Segment α)
  disjoint : PairwiseDisjoint segments

/-- Exact adjacent split of a point into two restrictions. -/
def splitPoint (p : Point α) (start len₁ len₂ : Nat) : Point α :=
  pointSup (Segment.restrict p start len₁)
    (Segment.restrict p (start + len₁) len₂)

namespace SegmentMap

/-- The point obtained by taking the union of all segment points. -/
def point (m : SegmentMap α) : Point α :=
  m.segments.foldr (fun s q => pointSup s.point q) empty

/-- Read a position from a map. -/
def read (m : SegmentMap α) (i : Nat) : Set α := m.point i

/-- A map is in separated canonical form when its list is strictly separated. -/
def NonemptyEntries (segments : List (Segment α)) : Prop :=
  ∀ s ∈ segments, 0 < s.len

def Canonical (m : SegmentMap α) : Prop :=
  NonemptyEntries m.segments ∧ Separated m.segments

/-- A map component is a nonmaximal part of another point when it is pointwise included. -/
def Part (p q : Point α) : Prop := p ≤ q

/-- A map is a refinement of a point when its denotation is included in it. -/
def Refines (m : SegmentMap α) (p : Point α) : Prop := m.point ≤ p

end SegmentMap

end Silmaril.PossibleString
