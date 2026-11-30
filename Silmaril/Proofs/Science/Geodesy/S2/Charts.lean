module

public import Silmaril.Science.Geodesy.S2.Defs
import Silmaril.Prelude.Geometry3.Thms
import Silmaril.Proofs.Science.Geodesy.S2.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Euclidean normalization and the cube seams. -/

public section

namespace Silmaril.Proofs.Science.Geodesy.S2

open Silmaril.Science.Geodesy.S2
open scoped RealInnerProductSpace

theorem faceUV_norm_sq (f : Face) (u v : ℝ) :
    Geometry3.norm (faceUVToXYZ f u v) ^ 2 = 1 + u ^ 2 + v ^ 2 := by
  rw [Geometry3.norm_sq_eq_dot, Vec3.dot_eq]
  cases f <;> simp only [faceUVToXYZ, Vec3.mk_apply_zero, Vec3.mk_apply_one,
    Vec3.mk_apply_two] <;> ring

private theorem faceUV_norm_ge_one (f : Face) (u v : ℝ) :
    1 ≤ Geometry3.norm (faceUVToXYZ f u v) :=
  (sq_le_sq₀ zero_le_one (Geometry3.norm_nonneg _)).mp (by
    rw [faceUV_norm_sq]; nlinarith only [sq_nonneg u, sq_nonneg v])

private theorem real_norm_inv_smul (x : Geometry3.Euclidean3) (hx : 0 < ‖x‖) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']

/-- Split the squared displacement into radial and angular terms. -/
private theorem normalization_identity (x y : Geometry3.Euclidean3)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖x‖ * ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 + (‖x‖ - ‖y‖) ^ 2 =
      ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_real, real_norm_inv_smul x hx, real_norm_inv_smul y hy,
    real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real x y]
  field_simp [hx.ne', hy.ne']
  ring

private theorem normalization_nonexpansive (x y : Geometry3.Euclidean3)
    (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    dist (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hxy : 1 ≤ ‖x‖ * ‖y‖ := hx.trans (le_mul_of_one_le_right (norm_nonneg _) hy)
  have hid := normalization_identity x y (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)
  have hmul := mul_le_mul_of_nonneg_right hxy (sq_nonneg ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖)
  rw [one_mul] at hmul
  linarith only [hid, hmul, sq_nonneg (‖x‖ - ‖y‖)]

private theorem point_norm_smul (k : ℝ) (p : Geometry3.Point) :
    Geometry3.norm (k • p) = |k| * Geometry3.norm p := by
  simp only [Geometry3.norm, Geometry3.toEuclidean, map_smul, norm_smul, Real.norm_eq_abs]

theorem faceUVChart_norm {radius : ℝ} (hr : 0 ≤ radius) (f : Face) (u v : ℝ) :
    Geometry3.norm (faceUVChart radius f u v) = radius := by
  have hn := zero_lt_one.trans_le (faceUV_norm_ge_one f u v)
  rw [faceUVChart, point_norm_smul, abs_of_nonneg (div_nonneg hr hn.le), div_mul_cancel₀ _ hn.ne']

private theorem faceUV_dist (f : Face) (u v u' v' : ℝ) :
    Geometry3.distance (faceUVToXYZ f u v) (faceUVToXYZ f u' v') =
      planarDistance (u, v) (u', v') := by
  rw [Geometry3.distance_eq_norm_sub, ← Real.sqrt_sq (Geometry3.norm_nonneg _),
    Geometry3.norm_sq_eq_dot, Vec3.dot_eq, planarDistance]
  congr 1
  cases f <;> simp only [faceUVToXYZ, Pi.sub_apply, Vec3.mk_apply_zero, Vec3.mk_apply_one,
    Vec3.mk_apply_two] <;> ring

theorem faceUVChart_chord_le {radius : ℝ} (hr : 0 ≤ radius) (f : Face) (u v u' v' : ℝ) :
    Geometry3.distance (faceUVChart radius f u v) (faceUVChart radius f u' v') ≤
      radius * planarDistance (u, v) (u', v') := by
  rw [← faceUV_dist f, Geometry3.distance, Geometry3.distance]
  simp only [faceUVChart, Geometry3.norm, Geometry3.toEuclidean, map_smul, div_eq_mul_inv,
    mul_smul, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left
    (normalization_nonexpansive _ _ (faceUV_norm_ge_one f u v) (faceUV_norm_ge_one f u' v')) hr

private theorem planarDistance_scale_bound (a b c d : ℝ × ℝ) {k : ℝ} (hk : 0 ≤ k)
    (h₁ : |a.1 - b.1| ≤ k * |c.1 - d.1|) (h₂ : |a.2 - b.2| ≤ k * |c.2 - d.2|) :
    planarDistance a b ≤ k * planarDistance c d := by
  unfold planarDistance
  rw [← Real.sqrt_sq hk, ← Real.sqrt_mul (sq_nonneg k)]
  apply Real.sqrt_le_sqrt
  rw [mul_add]
  apply add_le_add
  · have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hk (abs_nonneg _))).mpr h₁
    simpa only [mul_pow, sq_abs] using h
  · have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hk (abs_nonneg _))).mpr h₂
    simpa only [mul_pow, sq_abs] using h

theorem faceSTChart_chord_le {radius s t s' t' : ℝ} (hr : 0 ≤ radius) (f : Face)
    (hs : s ∈ stInterval) (ht : t ∈ stInterval) (hs' : s' ∈ stInterval)
    (ht' : t' ∈ stInterval) :
    Geometry3.distance (faceSTChart radius f s t) (faceSTChart radius f s' t') ≤
      radius * (8 / 3 * planarDistance (s, t) (s', t')) := by
  refine (faceUVChart_chord_le hr f _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hr)
  exact planarDistance_scale_bound _ _ (s, t) (s', t') (by norm_num)
    (stToUV_abs_sub_le hs hs') (stToUV_abs_sub_le ht ht')

private theorem abs_ratio_mem {a k : ℝ} (hk : 0 < k) (ha : |a| ≤ k) :
    a / k ∈ uvInterval := by
  apply abs_le.mp
  rw [abs_div, abs_of_pos hk]
  exact (div_le_one hk).mpr ha

private theorem chart_of_ray {p : Geometry3.Point} {radius k u v : ℝ} {f : Face}
    (hk : 0 < k) (hp : Geometry3.norm p = radius) (h : p = k • faceUVToXYZ f u v) :
    faceUVChart radius f u v = p := by
  rw [h, point_norm_smul, abs_of_pos hk] at hp
  dsimp only [faceUVChart]
  rw [← hp, mul_div_cancel_right₀ _ (zero_lt_one.trans_le (faceUV_norm_ge_one f u v)).ne',
    ← h]

private theorem exists_face_uv {p : Geometry3.Point} {radius : ℝ}
    (hr : 0 < radius) (hp : Geometry3.norm p = radius) :
    ∃ f u v, u ∈ uvInterval ∧ v ∈ uvInterval ∧ faceUVChart radius f u v = p := by
  have hne : p ≠ 0 := by
    intro h
    rw [h, Geometry3.norm, Geometry3.toEuclidean, map_zero, norm_zero] at hp
    exact hr.ne hp
  have positive {k : ℝ} (hx : |p.x| ≤ k) (hy : |p.y| ≤ k) (hz : |p.z| ≤ k) : 0 < k := by
    by_contra! hk
    have h₁ := abs_eq_zero.mp (le_antisymm (hx.trans hk) (abs_nonneg _))
    have h₂ := abs_eq_zero.mp (le_antisymm (hy.trans hk) (abs_nonneg _))
    have h₃ := abs_eq_zero.mp (le_antisymm (hz.trans hk) (abs_nonneg _))
    apply hne
    rw [← Vec3.mk_xyz p, h₁, h₂, h₃]
    funext i
    fin_cases i <;> rfl
  have xDominant (hy : |p.y| ≤ |p.x|) (hz : |p.z| ≤ |p.x|) :
      ∃ f u v, u ∈ uvInterval ∧ v ∈ uvInterval ∧ faceUVChart radius f u v = p := by
    have hk := positive le_rfl hy hz
    have hcoord : p.x ≠ 0 := abs_pos.mp hk
    rcases le_or_gt 0 p.x with h | h
    · have he := abs_of_nonneg h
      refine ⟨.posX, p.y / |p.x|, p.z / |p.x|, abs_ratio_mem hk hy, abs_ratio_mem hk hz,
        chart_of_ray hk hp ?_⟩
      funext i
      fin_cases i <;> simp [faceUVToXYZ, Pi.smul_apply, smul_eq_mul, he] <;>
        field_simp [hcoord]
    · have he := abs_of_neg h
      refine ⟨.negX, -p.z / |p.x|, -p.y / |p.x|, abs_ratio_mem hk (by rwa [abs_neg]),
        abs_ratio_mem hk (by rwa [abs_neg]), chart_of_ray hk hp ?_⟩
      funext i
      fin_cases i <;> simp [faceUVToXYZ, Pi.smul_apply, smul_eq_mul, he] <;>
        field_simp [hcoord]
  have yDominant (hx : |p.x| ≤ |p.y|) (hz : |p.z| ≤ |p.y|) :
      ∃ f u v, u ∈ uvInterval ∧ v ∈ uvInterval ∧ faceUVChart radius f u v = p := by
    have hk := positive hx le_rfl hz
    have hcoord : p.y ≠ 0 := abs_pos.mp hk
    rcases le_or_gt 0 p.y with h | h
    · have he := abs_of_nonneg h
      refine ⟨.posY, -p.x / |p.y|, p.z / |p.y|, abs_ratio_mem hk (by rwa [abs_neg]),
        abs_ratio_mem hk hz, chart_of_ray hk hp ?_⟩
      funext i
      fin_cases i <;> simp [faceUVToXYZ, Pi.smul_apply, smul_eq_mul, he] <;>
        field_simp [hcoord]
    · have he := abs_of_neg h
      refine ⟨.negY, -p.z / |p.y|, p.x / |p.y|, abs_ratio_mem hk (by rwa [abs_neg]),
        abs_ratio_mem hk hx, chart_of_ray hk hp ?_⟩
      funext i
      fin_cases i <;> simp [faceUVToXYZ, Pi.smul_apply, smul_eq_mul, he] <;>
        field_simp [hcoord]
  have zDominant (hx : |p.x| ≤ |p.z|) (hy : |p.y| ≤ |p.z|) :
      ∃ f u v, u ∈ uvInterval ∧ v ∈ uvInterval ∧ faceUVChart radius f u v = p := by
    have hk := positive hx hy le_rfl
    have hcoord : p.z ≠ 0 := abs_pos.mp hk
    rcases le_or_gt 0 p.z with h | h
    · have he := abs_of_nonneg h
      refine ⟨.posZ, -p.x / |p.z|, -p.y / |p.z|, abs_ratio_mem hk (by rwa [abs_neg]),
        abs_ratio_mem hk (by rwa [abs_neg]), chart_of_ray hk hp ?_⟩
      funext i
      fin_cases i <;> simp [faceUVToXYZ, Pi.smul_apply, smul_eq_mul, he] <;>
        field_simp [hcoord]
    · have he := abs_of_neg h
      refine ⟨.negZ, p.y / |p.z|, p.x / |p.z|, abs_ratio_mem hk hy, abs_ratio_mem hk hx,
        chart_of_ray hk hp ?_⟩
      funext i
      fin_cases i <;> simp [faceUVToXYZ, Pi.smul_apply, smul_eq_mul, he] <;>
        field_simp [hcoord]
  rcases le_total |p.x| |p.y| with hxy | hyx
  · rcases le_total |p.y| |p.z| with hyz | hzy
    · exact zDominant (hxy.trans hyz) hyz
    · exact yDominant hxy hzy
  · rcases le_total |p.x| |p.z| with hxz | hzx
    · exact zDominant hxz (hyx.trans hxz)
    · exact xDominant hyx hzx

theorem exists_face_st {p : Geometry3.Point} {radius : ℝ} (hr : 0 < radius)
    (hp : Geometry3.norm p = radius) :
    ∃ f s t, s ∈ stInterval ∧ t ∈ stInterval ∧ faceSTChart radius f s t = p := by
  obtain ⟨f, u, v, hu, hv, he⟩ := exists_face_uv hr hp
  refine ⟨f, uvToST u, uvToST v, uvToST_mem hu, uvToST_mem hv, ?_⟩
  simpa only [faceSTChart, stToUV_uvToST hu, stToUV_uvToST hv] using he

theorem seam_uv (k : Fin 12) (w : ℝ) :
    let e := seams k
    let a := e.firstEdge.coords (-1) 1 w
    let b := e.secondEdge.coords (-1) 1 (if e.reversed then -w else w)
    faceUVToXYZ e.firstFace a.1 a.2 = faceUVToXYZ e.secondFace b.1 b.2 := by
  fin_cases k <;> simp [seams, Edge.coords, faceUVToXYZ]

private theorem edge_project (e : Edge) (w : ℝ) :
    (stToUV (e.coords 0 1 w).1, stToUV (e.coords 0 1 w).2) =
      e.coords (-1) 1 (stToUV w) := by
  cases e <;> simp [Edge.coords, stToUV_zero, stToUV_one]

theorem seam_st (k : Fin 12) (radius w : ℝ) :
    let e := seams k
    let a := e.firstEdge.coords 0 1 w
    let b := e.secondEdge.coords 0 1 (if e.reversed then 1 - w else w)
    faceSTChart radius e.firstFace a.1 a.2 = faceSTChart radius e.secondFace b.1 b.2 := by
  dsimp only [faceSTChart]
  have ha := edge_project (seams k).firstEdge w
  have hb := edge_project (seams k).secondEdge (if (seams k).reversed then 1 - w else w)
  have hp : stToUV (if (seams k).reversed then 1 - w else w) =
      if (seams k).reversed then -stToUV w else stToUV w := by
    split <;> simp [*, stToUV_reflect]
  rw [hp] at hb
  have ha₁ := congrArg Prod.fst ha
  have ha₂ := congrArg Prod.snd ha
  have hb₁ := congrArg Prod.fst hb
  have hb₂ := congrArg Prod.snd hb
  dsimp only at ha₁ ha₂ hb₁ hb₂
  rw [ha₁, ha₂, hb₁, hb₂]
  exact congrArg (fun p : Geometry3.Point => (radius / Geometry3.norm p) • p)
    (seam_uv k (stToUV w))

end Silmaril.Proofs.Science.Geodesy.S2
