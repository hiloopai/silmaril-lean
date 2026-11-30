module

import Silmaril.Formats.Sqlite.Geopoly.Thms
import Mathlib.Tactic.Linarith

namespace Silmaril.Formats.Sqlite.Geopoly

private def base : Triangle :=
  ⟨(0, 0), (3, 0), (0, 3), by norm_num [determinant]⟩

private def clockwise : Triangle :=
  ⟨(0, 0), (0, 3), (3, 0), by norm_num [determinant]⟩

private def acrossEdge : Triangle :=
  ⟨(0, 0), (3, -1), (3, 0), by norm_num [determinant]⟩

private def atVertex : Triangle :=
  ⟨(3, 0), (5, 0), (3, 2), by norm_num [determinant]⟩

private def offset : Triangle :=
  ⟨(1, 0), (4, 0), (1, 3), by norm_num [determinant]⟩

private def farCorner : Triangle :=
  ⟨(3, 2), (3, 3), (2, 3), by norm_num [determinant]⟩

private noncomputable def inner : Triangle :=
  ⟨(1, 1), (3 / 2, 1), (1, 3 / 2), by norm_num [determinant]⟩

private theorem base_support (p : Point) :
    p ∈ base.support ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 3 := by
  simp only [Triangle.support, Set.mem_ofPred_eq, Triangle.weightB, Triangle.weightC,
    base, determinant, sub_zero, mul_zero, zero_mul]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem base_interior (p : Point) :
    p ∈ base.interior ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 3 := by
  simp only [Triangle.interior, Set.mem_ofPred_eq, Triangle.weightB, Triangle.weightC,
    base, determinant, sub_zero, mul_zero, zero_mul]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem orientationExample :
    base.signedArea = 9 / 2 ∧ clockwise.signedArea = -(9 / 2) ∧
    base.winding (1, 1) = some 1 ∧ clockwise.winding (1, 1) = some (-1) := by
  have hccw : base.counterclockwise := by norm_num [Triangle.counterclockwise,
    Triangle.signedArea, determinant, base]
  have hcw : ¬ clockwise.counterclockwise := by norm_num [Triangle.counterclockwise,
    Triangle.signedArea, determinant, clockwise]
  have hin : (1, 1) ∈ base.interior := by rw [base_interior]; norm_num
  have hin' : (1, 1) ∈ clockwise.interior := by
    norm_num [Triangle.interior, Triangle.weightB, Triangle.weightC, determinant, clockwise]
  exact ⟨by norm_num [Triangle.signedArea, determinant, base],
    by norm_num [Triangle.signedArea, determinant, clockwise],
    by simp [Triangle.winding, hin, hccw], by simp [Triangle.winding, hin', hcw]⟩

theorem windingBoundaryAndExterior :
    base.winding (1, 2) = none ∧ base.winding (1, 3) = some 0 := by
  norm_num [Triangle.winding, base_support, base_interior]

theorem edgeTouch :
    ∃ p, p ∈ base.boundary ∧ p ∈ acrossEdge.boundary := by
  refine ⟨(1, 0), ?_, ?_⟩
  · change (1, 0) ∈ base.support ∧ (1, 0) ∉ base.interior
    rw [base_support, base_interior]
    norm_num
  · rw [acrossEdge.boundary_eq_segments]
    exact Or.inl (Or.inr ⟨1 / 3, by norm_num, by norm_num, by norm_num [acrossEdge]⟩)

theorem edgeTouch_noPositiveOverlap : ¬ base.positiveOverlap acrossEdge := by
  rintro ⟨p, ha, hb⟩
  have hy := (base_interior p).mp ha |>.2.1
  have hw : 0 < acrossEdge.weightB p := hb.1
  simp [Triangle.weightB, determinant, acrossEdge] at hw
  linarith

theorem vertexTouch :
    base.support ∩ atVertex.support = ({(3, 0)} : Set Point) := by
  ext p
  constructor
  · rintro ⟨ha, hb⟩
    have ⟨_, hy, hsum⟩ := (base_support p).mp ha
    have hw : 0 ≤ atVertex.weightB p := hb.1
    simp [Triangle.weightB, determinant, atVertex] at hw
    exact Prod.ext (by linarith) (by linarith)
  · intro hp
    have he : p = (3, 0) := hp
    subst p
    exact ⟨by rw [base_support]; norm_num,
      by norm_num [Triangle.support, Triangle.weightB, Triangle.weightC, determinant, atVertex]⟩

theorem vertexTouch_noPositiveOverlap : ¬ base.positiveOverlap atVertex := by
  rintro ⟨p, ha, hb⟩
  have hsum := (base_interior p).mp ha |>.2.2
  have hy := (base_interior p).mp ha |>.2.1
  have hw : 0 < atVertex.weightB p := hb.1
  simp [Triangle.weightB, determinant, atVertex] at hw
  linarith

theorem positiveOverlapExample : base.positiveOverlap offset := by
  refine ⟨(2, 1 / 2), by rw [base_interior]; norm_num, ?_⟩
  norm_num [Triangle.interior, Triangle.weightB, Triangle.weightC, determinant, offset]

theorem bboxFalsePositive : base.bbox.overlaps farCorner.bbox ∧ ¬ base.intersects farCorner := by
  refine ⟨by norm_num [Bounds.overlaps, Triangle.bbox, base, farCorner], ?_⟩
  rintro ⟨p, ha, hb⟩
  have hsum := (base_support p).mp ha |>.2.2
  have hv : 0 ≤ farCorner.weightB p := hb.1
  norm_num [Triangle.weightB, determinant, farCorner] at hv
  linarith

theorem enclosureExample : inner.enclosedBy base := by
  intro p hp
  obtain ⟨hu, hv, huv⟩ := hp
  rw [base_support, ← inner.affine_weights p]
  change 0 ≤ 1 + inner.weightB p * (3 / 2 - 1) + inner.weightC p * (1 - 1) ∧
    0 ≤ 1 + inner.weightB p * (1 - 1) + inner.weightC p * (3 / 2 - 1) ∧
    (1 + inner.weightB p * (3 / 2 - 1) + inner.weightC p * (1 - 1)) +
      (1 + inner.weightB p * (1 - 1) + inner.weightC p * (3 / 2 - 1)) ≤ 3
  norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

end Silmaril.Formats.Sqlite.Geopoly
