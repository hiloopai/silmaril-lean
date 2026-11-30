module

public import Silmaril.Science.Geodesy.S2.Defs
import Silmaril.Proofs.Science.Geodesy.S2.Projection
import Silmaril.Proofs.Science.Geodesy.S2.Charts
import Silmaril.Proofs.Science.Geodesy.S2.Cells

/-! # Quadratic projection, face seams, and certified S2 chord radius -/

public section

namespace Silmaril.Science.Geodesy.S2

@[simp] theorem stToUV_zero : stToUV 0 = -1 := Proofs.Science.Geodesy.S2.stToUV_zero
@[simp] theorem stToUV_half : stToUV (1 / 2) = 0 := Proofs.Science.Geodesy.S2.stToUV_half
@[simp] theorem stToUV_one : stToUV 1 = 1 := Proofs.Science.Geodesy.S2.stToUV_one

theorem stToUV_reflect (s : ℝ) : stToUV (1 - s) = -stToUV s :=
  Proofs.Science.Geodesy.S2.stToUV_reflect s

theorem stToUV_strictMonoOn : StrictMonoOn stToUV stInterval :=
  Proofs.Science.Geodesy.S2.stToUV_strictMonoOn

theorem uvToST_strictMonoOn : StrictMonoOn uvToST uvInterval :=
  Proofs.Science.Geodesy.S2.uvToST_strictMonoOn

theorem stToUV_mem {s : ℝ} (hs : s ∈ stInterval) : stToUV s ∈ uvInterval :=
  Proofs.Science.Geodesy.S2.stToUV_mem hs

theorem uvToST_mem {u : ℝ} (hu : u ∈ uvInterval) : uvToST u ∈ stInterval :=
  Proofs.Science.Geodesy.S2.uvToST_mem hu

theorem uvToST_stToUV {s : ℝ} (hs : s ∈ stInterval) : uvToST (stToUV s) = s :=
  Proofs.Science.Geodesy.S2.uvToST_stToUV hs

theorem stToUV_uvToST {u : ℝ} (hu : u ∈ uvInterval) : stToUV (uvToST u) = u :=
  Proofs.Science.Geodesy.S2.stToUV_uvToST hu

/-- Bounds on the difference quotient in ordered ST coordinates, including across the midpoint. -/
theorem stToUV_slope_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    4 / 3 * (b - a) ≤ stToUV b - stToUV a ∧
      stToUV b - stToUV a ≤ 8 / 3 * (b - a) :=
  Proofs.Science.Geodesy.S2.stToUV_slope_bounds ha hab hb

theorem stToUV_abs_sub_le {a b : ℝ} (ha : a ∈ stInterval) (hb : b ∈ stInterval) :
    |stToUV a - stToUV b| ≤ 8 / 3 * |a - b| :=
  Proofs.Science.Geodesy.S2.stToUV_abs_sub_le ha hb

theorem faceUV_norm_sq (f : Face) (u v : ℝ) :
    Geometry3.norm (faceUVToXYZ f u v) ^ 2 = 1 + u ^ 2 + v ^ 2 :=
  Proofs.Science.Geodesy.S2.faceUV_norm_sq f u v

theorem faceUVChart_norm {radius : ℝ} (hr : 0 ≤ radius) (f : Face) (u v : ℝ) :
    Geometry3.norm (faceUVChart radius f u v) = radius :=
  Proofs.Science.Geodesy.S2.faceUVChart_norm hr f u v

theorem faceSTChart_norm {radius : ℝ} (hr : 0 ≤ radius) (f : Face) (s t : ℝ) :
    Geometry3.norm (faceSTChart radius f s t) = radius :=
  faceUVChart_norm hr f _ _

/-- Normalization to the unit sphere is nonexpansive on each face. Scaling to another radius
multiplies the bound by that radius. -/
theorem faceUVChart_chord_le {radius : ℝ} (hr : 0 ≤ radius) (f : Face) (u v u' v' : ℝ) :
    Geometry3.distance (faceUVChart radius f u v) (faceUVChart radius f u' v') ≤
      radius * planarDistance (u, v) (u', v') :=
  Proofs.Science.Geodesy.S2.faceUVChart_chord_le hr f u v u' v'

theorem faceSTChart_chord_le {radius s t s' t' : ℝ} (hr : 0 ≤ radius) (f : Face)
    (hs : s ∈ stInterval) (ht : t ∈ stInterval) (hs' : s' ∈ stInterval)
    (ht' : t' ∈ stInterval) :
    Geometry3.distance (faceSTChart radius f s t) (faceSTChart radius f s' t') ≤
      radius * (8 / 3 * planarDistance (s, t) (s', t')) :=
  Proofs.Science.Geodesy.S2.faceSTChart_chord_le hr f hs ht hs' ht'

/-- Every point on a positive-radius sphere has at least one closed-face ST representation. -/
theorem exists_face_st {p : Geometry3.Point} {radius : ℝ} (hr : 0 < radius)
    (hp : Geometry3.norm p = radius) :
    ∃ f s t, s ∈ stInterval ∧ t ∈ stInterval ∧ faceSTChart radius f s t = p :=
  Proofs.Science.Geodesy.S2.exists_face_st hr hp

theorem seam_uv (k : Fin 12) (w : ℝ) :
    let e := seams k
    let a := e.firstEdge.coords (-1) 1 w
    let b := e.secondEdge.coords (-1) 1 (if e.reversed then -w else w)
    faceUVToXYZ e.firstFace a.1 a.2 = faceUVToXYZ e.secondFace b.1 b.2 :=
  Proofs.Science.Geodesy.S2.seam_uv k w

theorem seam_st (k : Fin 12) (radius w : ℝ) :
    let e := seams k
    let a := e.firstEdge.coords 0 1 w
    let b := e.secondEdge.coords 0 1 (if e.reversed then 1 - w else w)
    faceSTChart radius e.firstFace a.1 a.2 = faceSTChart radius e.secondFace b.1 b.2 :=
  Proofs.Science.Geodesy.S2.seam_st k radius w

theorem Cell.stBounds_subset (c : Cell) : c.stBounds ⊆ stInterval ×ˢ stInterval :=
  Proofs.Science.Geodesy.S2.stBounds_subset c

theorem Cell.uvBounds_eq_image (c : Cell) :
    c.uvBounds = (fun st : ℝ × ℝ => (stToUV st.1, stToUV st.2)) '' c.stBounds :=
  Proofs.Science.Geodesy.S2.uvBounds_eq_image c

theorem Cell.root_stBounds (f : Face) : (Cell.root f).stBounds = stInterval ×ˢ stInterval :=
  Proofs.Science.Geodesy.S2.root_stBounds f

theorem Cell.centerST_mem (c : Cell) : c.centerST ∈ c.stBounds :=
  Proofs.Science.Geodesy.S2.centerST_mem c

theorem Cell.center_mem (c : Cell) (radius : ℝ) : c.center radius ∈ c.footprint radius :=
  Proofs.Science.Geodesy.S2.center_mem c radius

theorem Cell.child_stBounds_subset (c : Cell) (h : c.level < maxLevel) (i j : Fin 2) :
    (c.child h i j).stBounds ⊆ c.stBounds :=
  Proofs.Science.Geodesy.S2.child_stBounds_subset c h i j

theorem Cell.stBounds_iff_exists_child (c : Cell) (h : c.level < maxLevel) (st : ℝ × ℝ) :
    st ∈ c.stBounds ↔ ∃ i j : Fin 2, st ∈ (c.child h i j).stBounds :=
  Proofs.Science.Geodesy.S2.stBounds_iff_exists_child c h st

/-- The parent ST midpoint belongs to all four children. -/
theorem Cell.centerST_mem_child (c : Cell) (h : c.level < maxLevel) (i j : Fin 2) :
    c.centerST ∈ (c.child h i j).stBounds :=
  Proofs.Science.Geodesy.S2.centerST_mem_child c h i j

theorem Cell.footprint_iff_exists_child (c : Cell) (h : c.level < maxLevel) (radius : ℝ)
    (p : Geometry3.Point) :
    p ∈ c.footprint radius ↔ ∃ i j : Fin 2, p ∈ (c.child h i j).footprint radius :=
  Proofs.Science.Geodesy.S2.footprint_iff_exists_child c h radius p

theorem exists_cell_st (f : Face) {level : ℕ} (hl : level ≤ maxLevel)
    {st : ℝ × ℝ} (hs : st ∈ stInterval ×ˢ stInterval) :
    ∃ c : Cell, c.face = f ∧ c.level = level ∧ st ∈ c.stBounds :=
  Proofs.Science.Geodesy.S2.exists_cell_st f hl hs

theorem Cell.footprint_norm (c : Cell) {radius : ℝ} (hr : 0 ≤ radius)
    {p : Geometry3.Point} (hp : p ∈ c.footprint radius) : Geometry3.norm p = radius := by
  obtain ⟨st, _, rfl⟩ := hp
  exact faceSTChart_norm hr c.face st.1 st.2

/-- At every supported level the closed cell footprints cover the positive-radius sphere. -/
theorem exists_cell_footprint {radius : ℝ} {p : Geometry3.Point} (hr : 0 < radius)
    (hp : Geometry3.norm p = radius) {level : ℕ} (hl : level ≤ maxLevel) :
    ∃ c : Cell, c.level = level ∧ p ∈ c.footprint radius :=
  Proofs.Science.Geodesy.S2.exists_cell_footprint hr hp hl

/-- Every point of a closed cell is at most `radius * (4√2 / 3) / 2^level`
away from its center in Euclidean chord distance. -/
theorem Cell.chord_center_le (c : Cell) {radius : ℝ} (hr : 0 ≤ radius)
    {p : Geometry3.Point} (hp : p ∈ c.footprint radius) :
    Geometry3.distance p (c.center radius) ≤ centerChordBound radius c.level :=
  Proofs.Science.Geodesy.S2.chord_center_le c hr hp

theorem Cell.footprint_subset_closedBall (c : Cell) {radius : ℝ} (hr : 0 ≤ radius) :
    c.footprint radius ⊆ Geometry3.closedBall (c.center radius) (centerChordBound radius c.level) :=
  fun _ hp => c.chord_center_le hr hp

end Silmaril.Science.Geodesy.S2
