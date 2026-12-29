module

public import Silmaril.Prelude.SegmentMap.Defs
public import Silmaril.Prelude.Segment.Thms

@[expose] public section

namespace Silmaril.Proofs.Prelude.SegmentMap

universe u
open Silmaril.PossibleString
variable {α : Type u}

theorem point_mem_of_mem {m : SegmentMap α} {s : Segment α} (hs : s ∈ m.segments)
    {i : Nat} {x : α} (hx : x ∈ s.point i) : x ∈ m.point i := by
  have aux : ∀ xs : List (Segment α), s ∈ xs →
      x ∈ (xs.foldr (fun t q => pointSup t.point q) empty) i := by
    intro xs
    induction xs with
    | nil => simp
    | cons t ts ih =>
      intro hmem
      simp only [List.foldr]
      simp only [pointSup] at *
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Or.inl hx
      · exact Or.inr (ih hmem)
  exact aux m.segments hs

theorem splitPoint_eq_restrict (p : Point α) (start len₁ len₂ : Nat) :
    splitPoint p start len₁ len₂ = Segment.restrict p start (len₁ + len₂) := by
  funext i
  apply Set.ext
  intro x
  by_cases h₁ : start ≤ i ∧ i < start + len₁
  · have h : start ≤ i ∧ i < start + (len₁ + len₂) := by omega
    simp [splitPoint, Segment.restrict, pointSup, h₁, h]
  · by_cases h₂ : start + len₁ ≤ i ∧ i < start + len₁ + len₂
    · have h : start ≤ i ∧ i < start + (len₁ + len₂) := by omega
      simp [splitPoint, Segment.restrict, pointSup, h₂, h]
    · have h : ¬ (start ≤ i ∧ i < start + (len₁ + len₂)) := by omega
      simp [splitPoint, Segment.restrict, pointSup, h₁, h₂, h]

theorem restrict_union_left {p : Point α} (start len₁ len₂ : Nat) :
    Segment.restrict p start len₁ ≤
      Segment.restrict p start (len₁ + len₂) := by
  intro i x hx
  by_cases h₁ : start ≤ i ∧ i < start + len₁
  · have h : start ≤ i ∧ i < start + (len₁ + len₂) := by omega
    simpa [Segment.restrict, h₁, h] using hx
  · simp [Segment.restrict, h₁] at hx

theorem restrict_union_right {p : Point α} (start len₁ len₂ : Nat) :
    Segment.restrict p (start + len₁) len₂ ≤
      Segment.restrict p start (len₁ + len₂) := by
  intro i x hx
  by_cases h₂ : start + len₁ ≤ i ∧ i < start + len₁ + len₂
  · have h : start ≤ i ∧ i < start + (len₁ + len₂) := by omega
    simpa [Segment.restrict, h₂, h] using hx
  · simp [Segment.restrict, h₂] at hx

theorem part_refl (p : Point α) : SegmentMap.Part p p := fun _ _ hx => hx

theorem refines_of_eq {m : SegmentMap α} {p : Point α} (h : m.point = p) :
    SegmentMap.Refines m p := by simp [SegmentMap.Refines, h]

end Silmaril.Proofs.Prelude.SegmentMap
