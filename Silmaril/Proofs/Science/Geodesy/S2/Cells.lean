module

public import Silmaril.Science.Geodesy.S2.Defs
import Silmaril.Proofs.Science.Geodesy.S2.Charts
import Silmaril.Proofs.Science.Geodesy.S2.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Closed dyadic rectangles and the center bound. -/

public section

namespace Silmaril.Proofs.Science.Geodesy.S2

open Silmaril.Science.Geodesy.S2

private theorem axis_order (level i : ℕ) :
    axisLower level i ≤ axisCenter level i ∧ axisCenter level i ≤ axisUpper level i := by
  unfold axisLower axisCenter axisUpper
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

private theorem axis_subset {level i : ℕ} (hi : i < 2 ^ level) :
    axisBounds level i ⊆ stInterval := by
  intro x hx
  have hcast : (i : ℝ) + 1 ≤ (2 : ℝ) ^ level := by exact_mod_cast Nat.succ_le_of_lt hi
  refine ⟨(div_nonneg (Nat.cast_nonneg _) (by positivity)).trans hx.1, hx.2.trans ?_⟩
  exact (div_le_one (by positivity)).mpr hcast

theorem stBounds_subset (c : Cell) : c.stBounds ⊆ stInterval ×ˢ stInterval :=
  fun _ h => ⟨axis_subset c.i.isLt h.1, axis_subset c.j.isLt h.2⟩

theorem centerST_mem (c : Cell) : c.centerST ∈ c.stBounds :=
  ⟨axis_order c.level c.i, axis_order c.level c.j⟩

theorem center_mem (c : Cell) (radius : ℝ) : c.center radius ∈ c.footprint radius :=
  ⟨c.centerST, centerST_mem c, rfl⟩

private theorem axis_uv_image {level i : ℕ} (hi : i < 2 ^ level) :
    stToUV '' axisBounds level i =
      Set.Icc (stToUV (axisLower level i)) (stToUV (axisUpper level i)) := by
  obtain ⟨hL, hU⟩ := axis_order level i
  have hlow : axisLower level i ∈ stInterval := axis_subset hi ⟨le_rfl, hL.trans hU⟩
  have hupp : axisUpper level i ∈ stInterval := axis_subset hi ⟨hL.trans hU, le_rfl⟩
  have hm := stToUV_strictMonoOn
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' := axis_subset hi hs
    exact ⟨hm.monotoneOn hlow hs' hs.1, hm.monotoneOn hs' hupp hs.2⟩
  · intro hx
    have hx' : x ∈ uvInterval :=
      ⟨(stToUV_mem hlow).1.trans hx.1, hx.2.trans (stToUV_mem hupp).2⟩
    have hst := uvToST_mem hx'
    have he := stToUV_uvToST hx'
    refine ⟨uvToST x, ⟨(hm.le_iff_le hlow hst).mp ?_, (hm.le_iff_le hst hupp).mp ?_⟩, he⟩
    · rw [he]
      exact hx.1
    · rw [he]
      exact hx.2

theorem uvBounds_eq_image (c : Cell) :
    c.uvBounds = (fun st : ℝ × ℝ => (stToUV st.1, stToUV st.2)) '' c.stBounds := by
  rw [Cell.uvBounds, ← axis_uv_image c.i.isLt, ← axis_uv_image c.j.isLt]
  exact (Set.prodMap_image_prod stToUV stToUV _ _).symm

theorem root_stBounds (f : Face) : (Cell.root f).stBounds = stInterval ×ˢ stInterval := by
  change axisBounds 0 0 ×ˢ axisBounds 0 0 = _
  norm_num [axisBounds, axisLower, axisUpper, stInterval]

private theorem axis_child_low (n a : ℕ) :
    axisBounds (n + 1) (2 * a) = Set.Icc (axisLower n a) (axisCenter n a) := by
  unfold axisBounds axisLower axisCenter axisUpper
  push_cast
  rw [pow_succ]
  congr 1 <;> field_simp

private theorem axis_child_high (n a : ℕ) :
    axisBounds (n + 1) (2 * a + 1) = Set.Icc (axisCenter n a) (axisUpper n a) := by
  unfold axisBounds axisLower axisCenter axisUpper
  push_cast
  rw [pow_succ]
  congr 1 <;> field_simp
  ring

private theorem axis_child_subset (n a : ℕ) (bit : Fin 2) :
    axisBounds (n + 1) (2 * a + bit.val) ⊆ axisBounds n a := by
  fin_cases bit
  · change axisBounds (n + 1) (2 * a) ⊆ axisBounds n a
    rw [axis_child_low]
    exact Set.Icc_subset_Icc le_rfl (axis_order n a).2
  · change axisBounds (n + 1) (2 * a + 1) ⊆ axisBounds n a
    rw [axis_child_high]
    exact Set.Icc_subset_Icc (axis_order n a).1 le_rfl

private theorem axis_exists_child {n a : ℕ} {x : ℝ} (hx : x ∈ axisBounds n a) :
    ∃ bit : Fin 2, x ∈ axisBounds (n + 1) (2 * a + bit.val) := by
  rcases le_total x (axisCenter n a) with h | h
  · refine ⟨0, ?_⟩
    change x ∈ axisBounds (n + 1) (2 * a)
    rw [axis_child_low]
    exact ⟨hx.1, h⟩
  · refine ⟨1, ?_⟩
    change x ∈ axisBounds (n + 1) (2 * a + 1)
    rw [axis_child_high]
    exact ⟨h, hx.2⟩

theorem child_stBounds_subset (c : Cell) (h : c.level < maxLevel) (i j : Fin 2) :
    (c.child h i j).stBounds ⊆ c.stBounds :=
  fun _ hp => ⟨axis_child_subset c.level c.i i hp.1, axis_child_subset c.level c.j j hp.2⟩

theorem stBounds_iff_exists_child (c : Cell) (h : c.level < maxLevel) (st : ℝ × ℝ) :
    st ∈ c.stBounds ↔ ∃ i j : Fin 2, st ∈ (c.child h i j).stBounds := by
  constructor
  · intro hs
    obtain ⟨i, hi⟩ := axis_exists_child hs.1
    obtain ⟨j, hj⟩ := axis_exists_child hs.2
    exact ⟨i, j, hi, hj⟩
  · rintro ⟨i, j, hs⟩
    exact child_stBounds_subset c h i j hs

theorem centerST_mem_child (c : Cell) (h : c.level < maxLevel) (i j : Fin 2) :
    c.centerST ∈ (c.child h i j).stBounds := by
  have axis_mem_child (n a : ℕ) (bit : Fin 2) :
      axisCenter n a ∈ axisBounds (n + 1) (2 * a + bit.val) := by
    fin_cases bit
    · change axisCenter n a ∈ axisBounds (n + 1) (2 * a)
      rw [axis_child_low]
      exact ⟨(axis_order n a).1, le_rfl⟩
    · change axisCenter n a ∈ axisBounds (n + 1) (2 * a + 1)
      rw [axis_child_high]
      exact ⟨le_rfl, (axis_order n a).2⟩
  exact ⟨axis_mem_child c.level c.i i, axis_mem_child c.level c.j j⟩

theorem footprint_iff_exists_child (c : Cell) (h : c.level < maxLevel) (radius : ℝ)
    (p : Geometry3.Point) :
    p ∈ c.footprint radius ↔ ∃ i j : Fin 2, p ∈ (c.child h i j).footprint radius := by
  constructor
  · rintro ⟨st, hs, rfl⟩
    obtain ⟨i, j, hij⟩ := (stBounds_iff_exists_child c h st).mp hs
    exact ⟨i, j, st, hij, rfl⟩
  · rintro ⟨i, j, st, hs, hp⟩
    exact ⟨st, child_stBounds_subset c h i j hs, hp⟩

theorem exists_cell_st (f : Face) {level : ℕ} (hl : level ≤ maxLevel)
    {st : ℝ × ℝ} (hs : st ∈ stInterval ×ˢ stInterval) :
    ∃ c : Cell, c.face = f ∧ c.level = level ∧ st ∈ c.stBounds := by
  induction level with
  | zero => exact ⟨Cell.root f, rfl, rfl, by rwa [root_stBounds]⟩
  | succ n ih =>
    obtain ⟨c, hf, hn, hc⟩ := ih (by omega)
    have h : c.level < maxLevel := by omega
    obtain ⟨i, j, hij⟩ := (stBounds_iff_exists_child c h st).mp hc
    exact ⟨c.child h i j, hf, congrArg Nat.succ hn, hij⟩

theorem exists_cell_footprint {radius : ℝ} {p : Geometry3.Point} (hr : 0 < radius)
    (hp : Geometry3.norm p = radius) {level : ℕ} (hl : level ≤ maxLevel) :
    ∃ c : Cell, c.level = level ∧ p ∈ c.footprint radius := by
  obtain ⟨f, s, t, hs, ht, he⟩ := exists_face_st hr hp
  obtain ⟨c, hf, hl', hc⟩ := exists_cell_st f hl (st := (s, t)) ⟨hs, ht⟩
  exact ⟨c, hl', (s, t), hc, hf ▸ he⟩

private theorem axis_center_displacement {n a : ℕ} {x : ℝ} (hx : x ∈ axisBounds n a) :
    |x - axisCenter n a| ≤ 1 / ((2 : ℝ) ^ n * 2) := by
  have h₁ : axisCenter n a - axisLower n a = 1 / ((2 : ℝ) ^ n * 2) := by
    unfold axisCenter axisLower
    field_simp
    ring
  have h₂ : axisUpper n a - axisCenter n a = 1 / ((2 : ℝ) ^ n * 2) := by
    unfold axisCenter axisUpper
    field_simp
    ring
  exact abs_le.mpr ⟨by linarith only [hx.1, h₁], by linarith only [hx.2, h₂]⟩

private theorem planar_center_le (c : Cell) {st : ℝ × ℝ} (hs : st ∈ c.stBounds) :
    planarDistance st c.centerST ≤ Real.sqrt 2 / ((2 : ℝ) ^ c.level * 2) := by
  let d : ℝ := 1 / ((2 : ℝ) ^ c.level * 2)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have h₁ := (sq_le_sq₀ (abs_nonneg _) hd).mpr (axis_center_displacement hs.1)
  have h₂ := (sq_le_sq₀ (abs_nonneg _) hd).mpr (axis_center_displacement hs.2)
  rw [sq_abs] at h₁ h₂
  calc
    planarDistance st c.centerST ≤ Real.sqrt (2 * d ^ 2) := by
      apply Real.sqrt_le_sqrt
      change (st.1 - axisCenter c.level c.i) ^ 2 + (st.2 - axisCenter c.level c.j) ^ 2 ≤ _
      linarith only [h₁, h₂]
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd]; simp [d, div_eq_mul_inv]

theorem chord_center_le (c : Cell) {radius : ℝ} (hr : 0 ≤ radius)
    {p : Geometry3.Point} (hp : p ∈ c.footprint radius) :
    Geometry3.distance p (c.center radius) ≤ centerChordBound radius c.level := by
  obtain ⟨st, hs, rfl⟩ := hp
  have hst := stBounds_subset c hs
  have hcenter := stBounds_subset c (centerST_mem c)
  calc
    _ ≤ radius * (8 / 3 * planarDistance st c.centerST) :=
      faceSTChart_chord_le hr c.face hst.1 hst.2 hcenter.1 hcenter.2
    _ ≤ radius * (8 / 3 * (Real.sqrt 2 / ((2 : ℝ) ^ c.level * 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (planar_center_le c hs) (by norm_num)) hr
    _ = _ := by unfold centerChordBound; ring

end Silmaril.Proofs.Science.Geodesy.S2
