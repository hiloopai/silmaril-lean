module

public import Silmaril.Science.Astronomy.Solar.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public noncomputable section

namespace Silmaril.Proofs.Science.Astronomy.Solar

open Silmaril.Science.Astronomy Silmaril.Science.Astronomy.Solar
open scoped ComplexConjugate

private theorem unitCircle_exp (a : ℝ) : unitCircle a = Complex.exp (a * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact Complex.mk_eq_add_mul_I _ _

private theorem unitCircle_norm (a : ℝ) : ‖unitCircle a‖ = 1 := by
  simpa only [unitCircle_exp] using Complex.norm_exp_ofReal_mul_I a

private theorem unitCircle_add (a b : ℝ) : unitCircle (a + b) = unitCircle a * unitCircle b := by
  simp only [unitCircle_exp, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem unitCircle_neg (a : ℝ) : unitCircle (-a) = conj (unitCircle a) := by
  apply Complex.ext <;> simp [unitCircle]

theorem circularDistance_fullTurn (a b : ℝ) (k : ℤ) :
    circularDistance (a + k * (2 * Real.pi)) b = circularDistance a b := by
  have h : unitCircle (k * (2 * Real.pi)) = 1 := by
    apply Complex.ext
    · exact Real.cos_int_mul_two_pi k
    · simpa [unitCircle] using Real.sin_int_mul_two_pi_sub 0 k
  simp [circularDistance, unitCircle_add, h]

private theorem circularDistance_neg (a b : ℝ) :
    circularDistance (-a) (-b) = circularDistance a b := by
  simp only [circularDistance, unitCircle_neg, ← map_sub, Complex.norm_conj]

theorem circularDistance_le_abs (a b : ℝ) :
    circularDistance a b ≤ |a - b| := by
  have h : unitCircle a - unitCircle b = (unitCircle (a - b) - 1) * unitCircle b := by
    rw [sub_mul, one_mul, ← unitCircle_add, sub_add_cancel]
  rw [circularDistance, h, Complex.norm_mul, unitCircle_norm, mul_one, unitCircle_exp]
  rw [mul_comm, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem rotate_le (a b : ℝ) (z w : ℂ) :
    ‖unitCircle a * z - unitCircle b * w‖ ≤ ‖z - w‖ + circularDistance a b * ‖w‖ := by
  have h : unitCircle a * z - unitCircle b * w =
      unitCircle a * (z - w) + (unitCircle a - unitCircle b) * w := by ring
  rw [h]
  simpa only [Complex.norm_mul, circularDistance, unitCircle_norm, one_mul] using
    norm_add_le (unitCircle a * (z - w)) ((unitCircle a - unitCircle b) * w)

theorem circularDistance_add (a b c d : ℝ) :
    circularDistance (a + b) (c + d) ≤ circularDistance a c + circularDistance b d := by
  simp only [circularDistance, unitCircle_add]
  simpa only [circularDistance, unitCircle_norm, mul_one, add_comm] using
    rotate_le a c (unitCircle b) (unitCircle d)

theorem annualAberration_nonpositive (radiusAU : ℝ) (h : 0 < radiusAU) :
    annualAberration radiusAU ≤ 0 := by
  have hk : 0 ≤ aberrationAtOneAU := by
    unfold aberrationAtOneAU degrees
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) h.le

theorem annualAberration_bound {r s m : ℝ} (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s) :
    |annualAberration r - annualAberration s| ≤ aberrationAtOneAU * |r - s| / m ^ 2 := by
  have hr0 := hm.trans_le hr
  have hs0 := hm.trans_le hs
  have hk : 0 ≤ aberrationAtOneAU := by
    unfold aberrationAtOneAU degrees
    positivity
  have h : annualAberration r - annualAberration s =
      aberrationAtOneAU * (r - s) / (r * s) := by
    unfold annualAberration
    field_simp [hr0.ne', hs0.ne']
    ring
  rw [h, abs_div, abs_mul, abs_of_nonneg hk, abs_of_pos (mul_pos hr0 hs0)]
  exact div_le_div_of_nonneg_left (mul_nonneg hk (abs_nonneg _)) (sq_pos_of_pos hm)
    (by simpa only [pow_two] using mul_le_mul hr hs hm.le hr0.le)

theorem correctedLongitude_bound (p q : Orbit) {m : ℝ}
    (hm : 0 < m) (hp : m ≤ p.radiusAU) (hq : m ≤ q.radiusAU) :
    circularDistance p.correctedLongitude q.correctedLongitude ≤
      circularDistance p.geometricLongitudeRadians q.geometricLongitudeRadians +
        aberrationAtOneAU * |p.radiusAU - q.radiusAU| / m ^ 2 :=
  (circularDistance_add ..).trans
    (add_le_add le_rfl ((circularDistance_le_abs ..).trans (annualAberration_bound hm hp hq)))

theorem localSidereal_bound (tt tt' : Epoch .tt) (ut1 ut1' : Epoch .ut1) (lon lon' : ℝ) :
    circularDistance (localSidereal tt ut1 lon) (localSidereal tt' ut1' lon') ≤
      (2 * Real.pi * 1.00273781191135448) * |ut1.days - ut1'.days| +
        circularDistance (siderealPrecession tt) (siderealPrecession tt') +
        circularDistance lon lon' := by
  let speed : ℝ := 2 * Real.pi * 1.00273781191135448
  have h : earthRotation ut1 - earthRotation ut1' = speed * (ut1.days - ut1'.days) := by
    unfold earthRotation speed
    ring
  have hspeed : 0 ≤ speed := by unfold speed; positivity
  have hrotation : circularDistance (earthRotation ut1) (earthRotation ut1') ≤
      speed * |ut1.days - ut1'.days| := by
    refine (circularDistance_le_abs ..).trans_eq ?_
    rw [h, abs_mul, abs_of_nonneg hspeed]
  unfold localSidereal
  exact (circularDistance_add ..).trans
    (add_le_add ((circularDistance_add ..).trans (add_le_add hrotation le_rfl)) le_rfl)

private theorem norm_mk_sq (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp only [sq, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]

private theorem vec3_norm_sq (v : Vec3) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem norm_eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := (sq_eq_sq₀ ha hb).mp h

private theorem xy_norm_le (v : Vec3) : ‖xy v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), xy, norm_mk_sq, vec3_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem yz_norm_le (v : Vec3) : ‖yz v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), yz, norm_mk_sq, vec3_norm_sq]
  linarith [sq_nonneg (v 0)]

private theorem xz_norm_le (v : Vec3) : ‖xz v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), xz, norm_mk_sq, vec3_norm_sq]
  linarith [sq_nonneg (v 1)]

private theorem xy_sub (v w : Vec3) : xy (v - w) = xy v - xy w := rfl

theorem eclipticDirection_distance (a b : ℝ) :
    ‖eclipticDirection a - eclipticDirection b‖ = circularDistance a b := by
  apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [vec3_norm_sq]
  change (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 + (0 - 0 : ℝ) ^ 2 =
    ‖(⟨Real.cos a - Real.cos b, Real.sin a - Real.sin b⟩ : ℂ)‖ ^ 2
  simp [norm_mk_sq]

theorem eclipticDirection_unit (a : ℝ) : ‖eclipticDirection a‖ = 1 := by
  apply norm_eq_of_sq_eq (norm_nonneg _) zero_le_one
  rw [vec3_norm_sq]
  change Real.cos a ^ 2 + Real.sin a ^ 2 + (0 : ℝ) ^ 2 = 1 ^ 2
  simp [Real.cos_sq_add_sin_sq]

private theorem rotatedPair_normSq (a : ℝ) (z : ℂ) :
    (unitCircle a * z).re ^ 2 + (unitCircle a * z).im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← norm_mk_sq, ← norm_mk_sq]
  change ‖unitCircle a * z‖ ^ 2 = ‖z‖ ^ 2
  rw [Complex.norm_mul, unitCircle_norm, one_mul]

theorem equatorialDirection_norm (a : ℝ) (v : Vec3) :
    ‖equatorialDirection a v‖ = ‖v‖ := by
  apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [vec3_norm_sq, vec3_norm_sq]
  have h := rotatedPair_normSq a (yz v)
  change v 0 ^ 2 + (unitCircle a * yz v).re ^ 2 + (unitCircle a * yz v).im ^ 2 = _
  change _ = v 1 ^ 2 + v 2 ^ 2 at h
  linarith

theorem meridianDirection_norm (a : ℝ) (v : Vec3) :
    ‖meridianDirection a v‖ = ‖v‖ := by
  apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [vec3_norm_sq, vec3_norm_sq]
  have h := rotatedPair_normSq (-a) (xy v)
  change (unitCircle (-a) * xy v).re ^ 2 + (unitCircle (-a) * xy v).im ^ 2 + v 2 ^ 2 = _
  change _ = v 0 ^ 2 + v 1 ^ 2 at h
  linarith

theorem horizonDirection_norm (a : ℝ) (v : Vec3) :
    ‖horizonDirection a v‖ = ‖v‖ := by
  apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [vec3_norm_sq, vec3_norm_sq]
  have h := rotatedPair_normSq (-a) (xz v)
  change v 1 ^ 2 + (unitCircle (-a) * xz v).im ^ 2 + (unitCircle (-a) * xz v).re ^ 2 = _
  change _ = v 0 ^ 2 + v 2 ^ 2 at h
  linarith

private theorem equatorialDirection_sub (a : ℝ) (v w : Vec3) :
    equatorialDirection a (v - w) = equatorialDirection a v - equatorialDirection a w := by
  have h : yz (v - w) = yz v - yz w := rfl
  simp only [equatorialDirection, h, mul_sub, Complex.sub_re, Complex.sub_im]
  rw [WithLp.ext_iff]
  funext i
  fin_cases i <;> rfl

private theorem meridianDirection_sub (a : ℝ) (v w : Vec3) :
    meridianDirection a (v - w) = meridianDirection a v - meridianDirection a w := by
  simp only [meridianDirection, xy_sub, mul_sub, Complex.sub_re, Complex.sub_im]
  rw [WithLp.ext_iff]
  funext i
  fin_cases i <;> rfl

private theorem horizonDirection_sub (a : ℝ) (v w : Vec3) :
    horizonDirection a (v - w) = horizonDirection a v - horizonDirection a w := by
  have h : xz (v - w) = xz v - xz w := rfl
  simp only [horizonDirection, h, mul_sub, Complex.sub_re, Complex.sub_im]
  rw [WithLp.ext_iff]
  funext i
  fin_cases i <;> rfl

theorem equatorialDirection_bound (a b : ℝ) (v w : Vec3) :
    ‖equatorialDirection a v - equatorialDirection b w‖ ≤
      ‖v - w‖ + circularDistance a b * ‖w‖ := by
  have h : ‖equatorialDirection a w - equatorialDirection b w‖ =
      circularDistance a b * ‖yz w‖ := by
    rw [circularDistance, ← Complex.norm_mul, sub_mul]
    apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
    rw [vec3_norm_sq]
    let p := unitCircle a * yz w
    let q := unitCircle b * yz w
    change (w 0 - w 0) ^ 2 + (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 = ‖p - q‖ ^ 2
    rw [sub_self, zero_pow (by decide), zero_add, ← norm_mk_sq]
    rfl
  exact (norm_sub_le_norm_sub_add_norm_sub _ (equatorialDirection a w) _).trans (by
    rw [← equatorialDirection_sub, equatorialDirection_norm, h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (yz_norm_le w) (norm_nonneg _)))

theorem meridianDirection_bound (a b : ℝ) (v w : Vec3) :
    ‖meridianDirection a v - meridianDirection b w‖ ≤
      ‖v - w‖ + circularDistance a b * ‖w‖ := by
  have h : ‖meridianDirection a w - meridianDirection b w‖ =
      circularDistance a b * ‖xy w‖ := by
    rw [← circularDistance_neg a b, circularDistance, ← Complex.norm_mul, sub_mul]
    apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
    rw [vec3_norm_sq]
    change _ + (w 2 - w 2) ^ 2 = _
    rw [sub_self, zero_pow (by decide), add_zero, ← norm_mk_sq]
    rfl
  exact (norm_sub_le_norm_sub_add_norm_sub _ (meridianDirection a w) _).trans (by
    rw [← meridianDirection_sub, meridianDirection_norm, h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (xy_norm_le w) (norm_nonneg _)))

theorem horizonDirection_bound (a b : ℝ) (v w : Vec3) :
    ‖horizonDirection a v - horizonDirection b w‖ ≤
      ‖v - w‖ + circularDistance a b * ‖w‖ := by
  have h : ‖horizonDirection a w - horizonDirection b w‖ =
      circularDistance a b * ‖xz w‖ := by
    rw [← circularDistance_neg a b, circularDistance, ← Complex.norm_mul, sub_mul]
    apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
    rw [vec3_norm_sq]
    change (w 1 - w 1) ^ 2 + _ + _ = _
    rw [sub_self, zero_pow (by decide), zero_add, add_comm, ← norm_mk_sq]
    rfl
  exact (norm_sub_le_norm_sub_add_norm_sub _ (horizonDirection a w) _).trans (by
    rw [← horizonDirection_sub, horizonDirection_norm, h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (xz_norm_le w) (norm_nonneg _)))

theorem elevationPlane_norm (v : Vec3) : ‖elevationPlane v‖ = ‖v‖ := by
  apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [elevationPlane, norm_mk_sq, xy, norm_mk_sq, vec3_norm_sq]

private theorem norm_mul_unitCircle_arg (z : ℂ) :
    (‖z‖ : ℂ) * unitCircle z.arg = z := by
  rw [unitCircle_exp, Complex.norm_mul_exp_arg_mul_I]

private theorem phase_distance {z w : ℂ} {m : ℝ} (hm : 0 < m)
    (hz : m ≤ ‖z‖) :
    circularDistance z.arg w.arg ≤ 2 * ‖z - w‖ / m := by
  have hnorm : 0 < ‖z‖ := hm.trans_le hz
  have heq : (‖z‖ : ℂ) * (unitCircle z.arg - unitCircle w.arg) =
      (z - w) + (‖w‖ - ‖z‖ : ℂ) * unitCircle w.arg := by
    rw [mul_sub, norm_mul_unitCircle_arg, sub_mul, norm_mul_unitCircle_arg]
    ring
  have htri := norm_add_le (z - w) ((‖w‖ - ‖z‖ : ℂ) * unitCircle w.arg)
  have hdiff := abs_norm_sub_norm_le w z
  rw [norm_sub_rev w z] at hdiff
  rw [← heq, Complex.norm_mul, Complex.norm_of_nonneg hnorm.le] at htri
  have hterm : ‖(‖w‖ - ‖z‖ : ℂ) * unitCircle w.arg‖ = |‖w‖ - ‖z‖| := by
    rw [Complex.norm_mul, unitCircle_norm, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hterm] at htri
  rw [le_div_iff₀ hm, mul_comm, circularDistance]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (by linarith)

private theorem complex_eq_zero_iff (z : ℂ) : z = 0 ↔ z.re = 0 ∧ z.im = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hr, hi⟩
    apply Complex.ext <;> simp [hr, hi]

theorem phase_defined_iff (z : ℂ) : (phase z).isSome = true ↔ z ≠ 0 := by
  by_cases hz : z = 0
  · simp [phase, atan2?, hz]
  · simp [phase, atan2?, hz, not_congr (complex_eq_zero_iff z) |>.mp hz]

private theorem phase_eq_some_of_ne {z : ℂ} (hz : z ≠ 0) : phase z = some z.arg := by
  unfold phase atan2?
  rw [ite_eq_right ((not_congr (complex_eq_zero_iff z)).mp hz)]

private theorem phase_eq_some {z : ℂ} {m : ℝ} (hm : 0 < m) (hz : m ≤ ‖z‖) :
    phase z = some z.arg := phase_eq_some_of_ne (norm_pos_iff.mp (hm.trans_le hz))

private theorem projectedPhase_bound {z w : ℂ} {m budget : ℝ}
    (hm : 0 < m) (hz : m ≤ ‖z‖) (hw : m ≤ ‖w‖) (h : ‖z - w‖ ≤ budget) :
    ∃ a b, phase z = some a ∧ phase w = some b ∧ circularDistance a b ≤ 2 * budget / m :=
  ⟨z.arg, w.arg, phase_eq_some hm hz, phase_eq_some hm hw,
    (phase_distance hm hz).trans (by gcongr)⟩

theorem rightAscension_bound (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖xy v‖) (hw : m ≤ ‖xy w‖) :
    ∃ a b, rightAscension v = some a ∧ rightAscension w = some b ∧
      circularDistance a b ≤ 2 * ‖v - w‖ / m :=
  projectedPhase_bound hm hv hw (by rw [← xy_sub]; exact xy_norm_le _)

theorem azimuth_bound (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖xy v‖) (hw : m ≤ ‖xy w‖) :
    ∃ a b, azimuth v = some a ∧ azimuth w = some b ∧
      circularDistance a b ≤ 2 * ‖v - w‖ / m := by
  have hswap (x y : ℝ) : ‖(⟨y, x⟩ : ℂ)‖ = ‖(⟨x, y⟩ : ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_mk_sq, add_comm]
  apply projectedPhase_bound hm
  · rw [hswap]
    exact hv
  · rw [hswap]
    exact hw
  · change ‖(⟨v 1 - w 1, v 0 - w 0⟩ : ℂ)‖ ≤ _
    rw [hswap]
    exact xy_norm_le (v - w)

private theorem elevationPlane_bound (v w : Vec3) :
    ‖elevationPlane v - elevationPlane w‖ ≤ ‖v - w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), vec3_norm_sq]
  change ‖(⟨‖xy v‖ - ‖xy w‖, v 2 - w 2⟩ : ℂ)‖ ^ 2 ≤
    (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2
  rw [norm_mk_sq]
  have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (abs_norm_sub_norm_le (xy v) (xy w))
  rw [sq_abs, ← xy_sub] at h
  have hxy : ‖xy (v - w)‖ ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 := by
    rw [xy, norm_mk_sq]
    rfl
  rw [hxy] at h
  exact add_le_add h le_rfl

theorem declination_bound (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖v‖) (hw : m ≤ ‖w‖) :
    ∃ a b, declination v = some a ∧ declination w = some b ∧
      circularDistance a b ≤ 2 * ‖v - w‖ / m :=
  projectedPhase_bound hm (by rwa [elevationPlane_norm]) (by rwa [elevationPlane_norm])
    (elevationPlane_bound v w)

theorem altitude_bound (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖v‖) (hw : m ≤ ‖w‖) :
    ∃ a b, altitude v = some a ∧ altitude w = some b ∧
      circularDistance a b ≤ 2 * ‖v - w‖ / m :=
  projectedPhase_bound hm (by rwa [elevationPlane_norm]) (by rwa [elevationPlane_norm])
    (elevationPlane_bound v w)

private theorem hourAngle_norm (a : ℝ) (z : ℂ) : ‖unitCircle a * conj z‖ = ‖z‖ := by
  rw [Complex.norm_mul, unitCircle_norm, one_mul, Complex.norm_conj]

private theorem unitCircle_hourAngle (a : ℝ) (z : ℂ) (hz : z ≠ 0) :
    unitCircle (unitCircle a * conj z).arg = unitCircle a * conj (unitCircle z.arg) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply mul_left_cancel₀ hn
  calc
    _ = unitCircle a * conj z := by
      rw [← hourAngle_norm a z, norm_mul_unitCircle_arg]
    _ = (‖z‖ : ℂ) * (unitCircle a * conj (unitCircle z.arg)) := by
      conv_lhs => rw [← norm_mul_unitCircle_arg z, map_mul, Complex.conj_ofReal]
      ring

theorem hourAngle_bound (a b : ℝ) (v w : Vec3) {m : ℝ}
    (hm : 0 < m) (hv : m ≤ ‖xy v‖) (hw : m ≤ ‖xy w‖) :
    ∃ h k, hourAngle a v = some h ∧ hourAngle b w = some k ∧
      circularDistance h k ≤ circularDistance a b + 2 * ‖v - w‖ / m := by
  have hv0 := norm_pos_iff.mp (hm.trans_le hv)
  have hw0 := norm_pos_iff.mp (hm.trans_le hw)
  have h1 : m ≤ ‖unitCircle a * conj (xy v)‖ := by rwa [hourAngle_norm]
  have h2 : m ≤ ‖unitCircle b * conj (xy w)‖ := by rwa [hourAngle_norm]
  refine ⟨_, _, phase_eq_some hm h1, phase_eq_some hm h2, ?_⟩
  unfold circularDistance
  rw [unitCircle_hourAngle a (xy v) hv0, unitCircle_hourAngle b (xy w) hw0]
  refine (rotate_le ..).trans ?_
  rw [← map_sub, Complex.norm_conj, Complex.norm_conj, unitCircle_norm, mul_one, add_comm]
  refine add_le_add le_rfl ((phase_distance hm hv).trans ?_)
  apply div_le_div_of_nonneg_right _ hm.le
  rw [← xy_sub]
  exact mul_le_mul_of_nonneg_left (xy_norm_le _) zero_le_two

theorem rightAscension_defined_iff (v : Vec3) :
    (rightAscension v).isSome = true ↔ xy v ≠ 0 := phase_defined_iff _

theorem hourAngle_defined_iff (a : ℝ) (v : Vec3) :
    (hourAngle a v).isSome = true ↔ xy v ≠ 0 := by
  unfold hourAngle
  rw [phase_defined_iff, ← norm_ne_zero_iff, hourAngle_norm, norm_ne_zero_iff]

theorem declination_defined_iff (v : Vec3) :
    (declination v).isSome = true ↔ v ≠ 0 := by
  unfold declination
  rw [phase_defined_iff, ← norm_ne_zero_iff, elevationPlane_norm, norm_ne_zero_iff]

theorem altitude_defined_iff (v : Vec3) :
    (altitude v).isSome = true ↔ v ≠ 0 := declination_defined_iff v

theorem azimuth_defined_iff (v : Vec3) :
    (azimuth v).isSome = true ↔ ¬ (v 1 = 0 ∧ v 0 = 0) :=
  (phase_defined_iff _).trans (not_congr (complex_eq_zero_iff _))

theorem hourAngle_phase (a : ℝ) (v : Vec3) :
    (hourAngle a v).map unitCircle = (rightAscension v).map (fun ra => unitCircle (a - ra)) := by
  by_cases hv : xy v = 0
  · simp [hourAngle, rightAscension, hv, phase, atan2?]
  · have h : unitCircle a * conj (xy v) ≠ 0 := by
      rw [← norm_ne_zero_iff, hourAngle_norm, norm_ne_zero_iff]
      exact hv
    rw [hourAngle, rightAscension, phase_eq_some_of_ne h, phase_eq_some_of_ne hv]
    change some (unitCircle (unitCircle a * conj (xy v)).arg) =
      some (unitCircle (a - (xy v).arg))
    rw [unitCircle_hourAngle a (xy v) hv, sub_eq_add_neg, unitCircle_add, unitCircle_neg]

theorem equatorialProjection_ge_abs_cos (eclLon obliquity : ℝ) :
    |Real.cos obliquity| ≤ ‖xy (equatorialDirection obliquity (eclipticDirection eclLon))‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, xy, norm_mk_sq]
  change Real.cos obliquity ^ 2 ≤
    Real.cos eclLon ^ 2 + (unitCircle obliquity * (⟨Real.sin eclLon, 0⟩ : ℂ)).re ^ 2
  rw [Complex.mul_re]
  change _ ≤ Real.cos eclLon ^ 2 +
    (Real.cos obliquity * Real.sin eclLon - Real.sin obliquity * 0) ^ 2
  rw [mul_zero, sub_zero, mul_pow]
  have hc : Real.cos obliquity ^ 2 ≤ 1 := by
    linarith [Real.cos_sq_add_sin_sq obliquity, sq_nonneg (Real.sin obliquity)]
  have h : Real.cos obliquity ^ 2 * (Real.cos eclLon ^ 2 + Real.sin eclLon ^ 2) ≤
      Real.cos eclLon ^ 2 + Real.cos obliquity ^ 2 * Real.sin eclLon ^ 2 := by
    rw [mul_add]
    simpa only [one_mul] using
      add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.cos eclLon))) le_rfl
  rwa [Real.cos_sq_add_sin_sq, mul_one] at h

end Silmaril.Proofs.Science.Astronomy.Solar
