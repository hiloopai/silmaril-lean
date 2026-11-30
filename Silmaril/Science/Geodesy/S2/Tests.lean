module

import Silmaril.Science.Geodesy.S2.Thms
import Mathlib.Tactic.NormNum

/-! Exact fixtures for the quadratic projection, face orientations, and closed cell boundaries. -/

namespace Silmaril.Science.Geodesy.S2

noncomputable section

example : stToUV (1 / 4) = -5 / 12 ∧ stToUV (3 / 4) = 5 / 12 := by
  norm_num [stToUV]

example : uvToST (-5 / 12) = 1 / 4 ∧ uvToST (5 / 12) = 3 / 4 := by
  constructor
  · rw [← (show stToUV (1 / 4) = -5 / 12 by norm_num [stToUV])]
    exact uvToST_stToUV (by norm_num [stInterval])
  · rw [← (show stToUV (3 / 4) = 5 / 12 by norm_num [stToUV])]
    exact uvToST_stToUV (by norm_num [stInterval])

example (u v : ℝ) :
    faceUVToXYZ .posX u v = Vec3.mk 1 u v ∧ faceUVToXYZ .posY u v = Vec3.mk (-u) 1 v ∧
    faceUVToXYZ .posZ u v = Vec3.mk (-u) (-v) 1 ∧
    faceUVToXYZ .negX u v = Vec3.mk (-1) (-v) (-u) ∧
    faceUVToXYZ .negY u v = Vec3.mk v (-1) (-u) ∧ faceUVToXYZ .negZ u v = Vec3.mk v u (-1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Each of the 24 directed face edges appears in the seam table.
example (f : Face) (edge : Edge) :
    ∃ k : Fin 12, ((seams k).firstFace = f ∧ (seams k).firstEdge = edge) ∨
      ((seams k).secondFace = f ∧ (seams k).secondEdge = edge) := by
  cases f <;> cases edge <;> decide

-- The +X/+Y seam preserves the free coordinate.
example (w : ℝ) : faceUVToXYZ .posX 1 w = faceUVToXYZ .posY (-1) w :=
  seam_uv 1 w

-- The +X/+Z seam reverses the free coordinate.
example (r w : ℝ) : faceSTChart r .posX w 1 = faceSTChart r .posZ 0 (1 - w) :=
  seam_st 3 r w

-- A non-corner point on the reversed seam belongs to two different closed roots.
example (r : ℝ) :
    faceSTChart r .posX (1 / 4) 1 ∈ (Cell.root .posX).footprint r ∩ (Cell.root .posZ).footprint r := by
  constructor
  · refine ⟨(1 / 4, 1), ?_, rfl⟩
    norm_num [Cell.root_stBounds, stInterval]
  · refine ⟨(0, 3 / 4), ?_, ?_⟩
    · norm_num [Cell.root_stBounds, stInterval]
    · have h := seam_st 3 r (1 / 4)
      change faceSTChart r .posX (1 / 4) 1 = faceSTChart r .posZ 0 (1 - 1 / 4) at h
      norm_num at h ⊢
      exact h.symm

private theorem root_can_split : (Cell.root .posX).level < maxLevel := by
  decide

example (i j : Fin 2) :
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ ((Cell.root .posX).child root_can_split i j).stBounds := by
  simpa [Cell.centerST, Cell.root, axisCenter] using
    (Cell.root .posX).centerST_mem_child root_can_split i j

private def cornerCell : Cell := ⟨.negZ, 2, by decide, 3, 0⟩

example : cornerCell.centerST = (7 / 8, 1 / 8) := by
  change (axisCenter 2 3, axisCenter 2 0) = _
  norm_num [axisCenter]

-- Right and upper ST endpoints both belong to the level-two cell.
example (r : ℝ) (hr : 0 ≤ r) :
    Geometry3.distance (faceSTChart r .negZ 1 (1 / 4)) (cornerCell.center r) ≤
      r * (Real.sqrt 2 / 3) := by
  convert cornerCell.chord_center_le hr (p := faceSTChart r .negZ 1 (1 / 4)) ?_ using 1
  · unfold centerChordBound cornerCell
    ring
  · refine ⟨(1, 1 / 4), ?_, rfl⟩
    change (1, (1 / 4 : ℝ)) ∈ axisBounds 2 3 ×ˢ axisBounds 2 0
    norm_num [axisBounds, axisLower, axisUpper]

end

end Silmaril.Science.Geodesy.S2
