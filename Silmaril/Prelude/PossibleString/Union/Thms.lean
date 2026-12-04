module

public import Silmaril.Prelude.PossibleString.Basic
public import Silmaril.Prelude.PossibleString.Union.Defs

@[expose] public section
namespace Silmaril.PossibleString

universe u

theorem compatible_comm {α : Type u} {p q : Point α} :
    compatible p q ↔ compatible q p := by
  constructor
  · intro h n x y hx hy
    exact (h n hy hx).symm
  · intro h n x y hx hy
    exact (h n hy hx).symm

theorem rawUnion_comm {α : Type u} (p q : Point α) : rawUnion p q = rawUnion q p := by
  funext n
  ext x
  simp [rawUnion, or_comm]

theorem rawUnion_assoc {α : Type u} (p q r : Point α) :
    rawUnion (rawUnion p q) r = rawUnion p (rawUnion q r) := by
  funext n
  ext x
  simp [rawUnion, or_assoc]

theorem partialUnion_comm {α : Type u} (p q : DPoint α) :
    partialUnion p q = partialUnion q p := by
  classical
  by_cases h : compatible p.point q.point
  · have h' : compatible q.point p.point := compatible_comm.mp h
    simp [partialUnion, h, h', rawUnion_comm]
  · have h' : ¬compatible q.point p.point := by
      intro hq
      exact h (compatible_comm.mpr hq)
    simp [partialUnion, h, h']

theorem partialUnion_empty_left {α : Type u} (p : DPoint α) :
    partialUnion (emptyDPoint α) p = some p := by
  cases p with
  | mk point deterministic finiteSupport =>
    have hc : compatible (empty : Point α) point := by
      intro n x y hx hy
      simp [empty] at hx
    simp only [partialUnion]
    split
    · apply congrArg some
      congr
      funext n
      ext x
      simp [rawUnion, empty, emptyDPoint]
    · contradiction

theorem partialUnion_empty_right {α : Type u} (p : DPoint α) :
    partialUnion p (emptyDPoint α) = some p := by
  rw [partialUnion_comm, partialUnion_empty_left]

theorem partialUnion_defined_iff {α : Type u} (p q : DPoint α) :
    (partialUnion p q).isSome ↔ compatible p.point q.point := by
  simp [partialUnion]

theorem partialUnion_point {α : Type u} {p q : DPoint α} (h : compatible p.point q.point) :
    ∃ r, partialUnion p q = some r ∧ r.point = rawUnion p.point q.point := by
  classical
  refine ⟨(partialUnion p q).get (by simp [partialUnion, h]), by simp [partialUnion, h], ?_⟩
  simp [partialUnion, h]

theorem partialUnion_assoc_of_compatible {α : Type u} (p q r : DPoint α)
    (hpq : compatible p.point q.point) (hpr : compatible p.point r.point)
    (hqr : compatible q.point r.point) :
    ∃ left right, partialUnion (partialUnion p q |>.get (by simp [partialUnion, hpq])) r = some left ∧
      partialUnion p (partialUnion q r |>.get (by simp [partialUnion, hqr])) = some right ∧
      left.point = right.point := by
  have hleft : compatible (rawUnion p.point q.point) r.point := by
    intro n x y hx hy
    rcases hx with hx | hx
    · exact hpr n hx hy
    · exact hqr n hx hy
  have hright : compatible p.point (rawUnion q.point r.point) := by
    intro n x y hx hy
    rcases hy with hy | hy
    · exact hpq n hx hy
    · exact hpr n hx hy
  let inner := (partialUnion p q).get (by simp [partialUnion, hpq])
  let innerRight := (partialUnion q r).get (by simp [partialUnion, hqr])
  have innerPoint : inner.point = rawUnion p.point q.point := by
    simp [inner, partialUnion, hpq]
  have innerRightPoint : innerRight.point = rawUnion q.point r.point := by
    simp [innerRight, partialUnion, hqr]
  have hleft' : compatible inner.point r.point := by simpa [innerPoint] using hleft
  have hright' : compatible p.point innerRight.point := by simpa [innerRightPoint] using hright
  obtain ⟨left, hleftEq, hleftPoint⟩ := partialUnion_point hleft'
  obtain ⟨right, hrightEq, hrightPoint⟩ := partialUnion_point hright'
  refine ⟨left, right, hleftEq, hrightEq, ?_⟩
  rw [hleftPoint, hrightPoint, innerPoint, innerRightPoint, rawUnion_assoc]

end Silmaril.PossibleString
