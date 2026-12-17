module

public import Silmaril.Prelude.SegmentMap.Defs
import Silmaril.Proofs.Prelude.SegmentMap.Basic

@[expose] public section

namespace Silmaril.PossibleString

universe u
variable {α : Type u}

theorem splitPoint_eq_restrict (p : Point α) (start len₁ len₂ : Nat) :
    splitPoint p start len₁ len₂ = Segment.restrict p start (len₁ + len₂) :=
  Proofs.Prelude.SegmentMap.splitPoint_eq_restrict p start len₁ len₂

theorem segmentMap_point_mem_of_mem {m : SegmentMap α} {s : Segment α} (hs : s ∈ m.segments)
    {i : Nat} {x : α} (hx : x ∈ s.point i) : x ∈ m.point i :=
  Proofs.Prelude.SegmentMap.point_mem_of_mem hs hx

theorem restrict_union_left {p : Point α} (start len₁ len₂ : Nat) :
    Segment.restrict p start len₁ ≤ Segment.restrict p start (len₁ + len₂) :=
  Proofs.Prelude.SegmentMap.restrict_union_left start len₁ len₂

theorem restrict_union_right {p : Point α} (start len₁ len₂ : Nat) :
    Segment.restrict p (start + len₁) len₂ ≤ Segment.restrict p start (len₁ + len₂) :=
  Proofs.Prelude.SegmentMap.restrict_union_right start len₁ len₂

theorem part_refl (p : Point α) : SegmentMap.Part p p :=
  Proofs.Prelude.SegmentMap.part_refl p

theorem refines_of_eq {m : SegmentMap α} {p : Point α} (h : m.point = p) :
    SegmentMap.Refines m p := Proofs.Prelude.SegmentMap.refines_of_eq h

end Silmaril.PossibleString
