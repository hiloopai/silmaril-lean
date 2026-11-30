module

public import Silmaril.Science.Geodesy.Defs
public import Silmaril.Prelude.Geometry3.Thms

public section

namespace Silmaril.Proofs.Science.Geodesy

open Silmaril.Science.Geodesy

theorem normalize_eq_iff (x y : Radians) :
    Longitude.normalize x = Longitude.normalize y ↔ Longitude.PeriodicEquivalent x y := by
  constructor
  · intro h
    have h' := congrArg (fun lon : Longitude => lon.angle.value) h
    change (x.value : Real.Angle).toReal = (y.value : Real.Angle).toReal at h'
    have hd : ((x.value - y.value : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, Real.Angle.toReal_inj.mp h', sub_self]
    obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hd
    exact ⟨k, by simpa only [zsmul_eq_mul] using hk.symm⟩
  · rintro ⟨k, hk⟩
    have hd : ((x.value - y.value : ℝ) : Real.Angle) = 0 :=
      Real.Angle.coe_eq_zero_iff.mpr ⟨k, by simpa only [zsmul_eq_mul] using hk.symm⟩
    rw [Real.Angle.coe_sub, sub_eq_zero] at hd
    unfold Longitude.normalize
    simp only [hd]

theorem normalize_canonical (x : Longitude) : Longitude.normalize x.angle = x := by
  obtain ⟨⟨x⟩, hx⟩ := x
  unfold Longitude.normalize
  simp only [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hx]

theorem normalize_antimeridian :
    Longitude.normalize ⟨-Real.pi⟩ = Longitude.normalize ⟨Real.pi⟩ := by
  apply (normalize_eq_iff _ _).mpr
  exact ⟨-1, by push_cast; ring⟩

theorem locationEquivalence : Equivalence GeodeticLocation.Equivalent where
  refl p := ⟨rfl, Or.inl rfl⟩
  symm := by
    rintro p q ⟨hlat, hlon | hpole⟩
    · exact ⟨hlat.symm, Or.inl hlon.symm⟩
    · exact ⟨hlat.symm, Or.inr (by simpa only [GeodeticLocation.IsPole, ← hlat] using hpole)⟩
  trans := by
    rintro p q r ⟨hpq, hlon | hpole⟩ ⟨hqr, hqrLon | hqPole⟩
    · exact ⟨hpq.trans hqr, Or.inl (hlon.trans hqrLon)⟩
    · exact ⟨hpq.trans hqr, Or.inr (by simpa only [GeodeticLocation.IsPole, hpq] using hqPole)⟩
    · exact ⟨hpq.trans hqr, Or.inr hpole⟩
    · exact ⟨hpq.trans hqr, Or.inr hpole⟩

theorem normalDirection_congr {p q : GeodeticLocation} (h : p.Equivalent q) :
    normalDirection p = normalDirection q := by
  obtain ⟨φ, lon⟩ := p
  obtain ⟨ψ, μ⟩ := q
  rcases h with ⟨rfl, rfl | h⟩
  · rfl
  · have hc : Real.cos φ.angle.value = 0 := by
      rcases h with h | h
      · change φ = Latitude.northPole at h
        rw [h]
        exact Real.cos_pi_div_two
      · change φ = Latitude.southPole at h
        rw [h]
        change Real.cos (-(Real.pi / 2)) = 0
        rw [Real.cos_neg, Real.cos_pi_div_two]
    simp [normalDirection, hc]

theorem ellipsoid_toBodyFixed_congr (e : Ellipsoid) {p q : GeodeticLocation}
    (h : p.Equivalent q) (offsetMeters : ℝ) :
    e.toBodyFixed p offsetMeters = e.toBodyFixed q offsetMeters := by
  simp only [Ellipsoid.toBodyFixed, Ellipsoid.surfaceBodyFixed, h.1, normalDirection_congr h]

private theorem norm_mk_sq (x y z : ℝ) :
    Geometry3.norm (Vec3.mk x y z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [Geometry3.norm_sq_eq_dot, Vec3.dot_eq]
  change x * x + y * y + z * z = _
  ring

theorem norm_normalDirection (p : GeodeticLocation) : Geometry3.norm (normalDirection p) = 1 := by
  have hsq : Geometry3.norm (normalDirection p) ^ 2 = 1 := by
    rw [normalDirection, norm_mk_sq]
    calc
      _ = Real.cos p.latitude.angle.value ^ 2 *
          (Real.sin p.longitude.angle.value ^ 2 + Real.cos p.longitude.angle.value ^ 2) +
          Real.sin p.latitude.angle.value ^ 2 := by ring
      _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, add_comm, Real.sin_sq_add_cos_sq]
  nlinarith [Geometry3.norm_nonneg (normalDirection p)]

private theorem denominator_sq (e : Ellipsoid) (lat : Latitude .geodetic) :
    e.normalDenominator lat ^ 2 =
      (e.equatorialRadius * Real.cos lat.angle.value) ^ 2 +
      (e.polarRadius * Real.sin lat.angle.value) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem normalDenominator_bounds (e : Ellipsoid) (lat : Latitude .geodetic) :
    e.polarRadius ≤ e.normalDenominator lat ∧ e.normalDenominator lat ≤ e.equatorialRadius := by
  have hpos := e.polarRadius_pos
  have hle := e.polarRadius_le
  have ha : 0 < e.equatorialRadius := hpos.trans_le hle
  have hd : 0 ≤ e.normalDenominator lat := Real.sqrt_nonneg _
  have haxes : e.polarRadius ^ 2 ≤ e.equatorialRadius ^ 2 := by nlinarith
  have htrig := Real.sin_sq_add_cos_sq lat.angle.value
  have hdsq := denominator_sq e lat
  constructor
  · have hmul := mul_le_mul_of_nonneg_right haxes (sq_nonneg (Real.cos lat.angle.value))
    have hunit := congrArg (e.polarRadius ^ 2 * ·) htrig
    apply (sq_le_sq₀ hpos.le hd).mp
    nlinarith only [hdsq, hmul, hunit]
  · have hmul := mul_le_mul_of_nonneg_right haxes (sq_nonneg (Real.sin lat.angle.value))
    have hunit := congrArg (e.equatorialRadius ^ 2 * ·) htrig
    apply (sq_le_sq₀ hd ha.le).mp
    nlinarith only [hdsq, hmul, hunit]

theorem surface_scaledNormal (e : Ellipsoid) (p : GeodeticLocation) :
    let q := e.surfaceBodyFixed p
    Vec3.mk (q.x / e.equatorialRadius ^ 2) (q.y / e.equatorialRadius ^ 2)
      (q.z / e.polarRadius ^ 2) =
        (e.normalDenominator p.latitude)⁻¹ • normalDirection p := by
  let a := e.equatorialRadius
  let b := e.polarRadius
  have ha : a ≠ 0 := (e.polarRadius_pos.trans_le e.polarRadius_le).ne'
  have hb : b ≠ 0 := e.polarRadius_pos.ne'
  have hd : e.normalDenominator p.latitude ≠ 0 :=
    (e.polarRadius_pos.trans_le (normalDenominator_bounds e p.latitude).1).ne'
  funext i
  fin_cases i
  · change (a ^ 2 * (normalDirection p).x / _ / a ^ 2) = _ * (normalDirection p).x
    field_simp
  · change (a ^ 2 * (normalDirection p).y / _ / a ^ 2) = _ * (normalDirection p).y
    field_simp
  · change (b ^ 2 * (normalDirection p).z / _ / b ^ 2) = _ * (normalDirection p).z
    field_simp

theorem surface_levelSet (e : Ellipsoid) (p : GeodeticLocation) :
    let q := e.surfaceBodyFixed p
    (q.x / e.equatorialRadius) ^ 2 + (q.y / e.equatorialRadius) ^ 2 +
      (q.z / e.polarRadius) ^ 2 = 1 := by
  let a := e.equatorialRadius
  let b := e.polarRadius
  let d := e.normalDenominator p.latitude
  let φ := p.latitude.angle.value
  let lon := p.longitude.angle.value
  have ha : a ≠ 0 := (e.polarRadius_pos.trans_le e.polarRadius_le).ne'
  have hb : b ≠ 0 := e.polarRadius_pos.ne'
  have hd : d ≠ 0 := (e.polarRadius_pos.trans_le (normalDenominator_bounds e p.latitude).1).ne'
  change (a ^ 2 * (Real.cos φ * Real.cos lon) / d / a) ^ 2 +
    (a ^ 2 * (Real.cos φ * Real.sin lon) / d / a) ^ 2 +
    (b ^ 2 * Real.sin φ / d / b) ^ 2 = 1
  calc
    _ = ((a * Real.cos φ) ^ 2 * (Real.sin lon ^ 2 + Real.cos lon ^ 2) +
        (b * Real.sin φ) ^ 2) / d ^ 2 := by field_simp; ring
    _ = 1 := by
      rw [Real.sin_sq_add_cos_sq, mul_one, ← denominator_sq e p.latitude, div_self (pow_ne_zero 2 hd)]

private theorem norm_meridian_sq (lon x z : ℝ) :
    Geometry3.norm (Vec3.mk (x * Real.cos lon) (x * Real.sin lon) z) ^ 2 = x ^ 2 + z ^ 2 := by
  rw [norm_mk_sq]
  calc
    _ = x ^ 2 * (Real.sin lon ^ 2 + Real.cos lon ^ 2) + z ^ 2 := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem sameGeodeticCoordinates_distance_le (e : Ellipsoid) (p : GeodeticLocation)
    (h : ℝ) :
    Geometry3.distance (e.sameGeodeticCoordinates p h).1 (e.sameGeodeticCoordinates p h).2 ≤
      2 * (e.equatorialRadius - e.polarRadius) := by
  let a := e.equatorialRadius
  let b := e.polarRadius
  let d := e.normalDenominator p.latitude
  let φ := p.latitude.angle.value
  let lon := p.longitude.angle.value
  let u := a * Real.cos φ / d
  let v := b * Real.sin φ / d
  let δ := a - b
  obtain ⟨hbd, hda⟩ := normalDenominator_bounds e p.latitude
  change b ≤ d at hbd
  change d ≤ a at hda
  have hd := (e.polarRadius_pos.trans_le hbd).ne'
  have hδ : 0 ≤ δ := sub_nonneg.mpr e.polarRadius_le
  -- Dividing the normal-weighted semiaxes by d gives a unit meridian vector.
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    rw [div_pow, div_pow, ← add_div, ← denominator_sq e p.latitude, div_self (pow_ne_zero 2 hd)]
  -- Split the displacement into axis scaling around d and a vertical correction.
  let w := Vec3.mk (((a - d) * u) * Real.cos lon) (((a - d) * u) * Real.sin lon) ((b - d) * v)
  let z := Vec3.mk 0 0 (-(δ * Real.sin φ))
  have hw : Geometry3.norm w ≤ δ := by
    apply (sq_le_sq₀ (Geometry3.norm_nonneg w) hδ).mp
    dsimp only [w]
    rw [norm_meridian_sq]
    have hx : (a - d) ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (sub_nonneg.mpr hda) hδ).mpr (by
      dsimp only [δ]
      linarith)
    have hz : (b - d) ^ 2 ≤ δ ^ 2 := by
      rw [show b - d = -(d - b) by ring, neg_sq]
      apply (sq_le_sq₀ (sub_nonneg.mpr hbd) hδ).mpr
      dsimp only [δ]
      linarith
    calc
      _ = (a - d) ^ 2 * u ^ 2 + (b - d) ^ 2 * v ^ 2 := by ring
      _ ≤ δ ^ 2 * u ^ 2 + δ ^ 2 * v ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hx (sq_nonneg u))
          (mul_le_mul_of_nonneg_right hz (sq_nonneg v))
      _ = δ ^ 2 := by rw [← mul_add, huv, mul_one]
  have hz : Geometry3.norm z ≤ δ := by
    apply (sq_le_sq₀ (Geometry3.norm_nonneg z) hδ).mp
    dsimp only [z]
    rw [norm_mk_sq, neg_sq, mul_pow, show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num, zero_add]
    have hsin : |Real.sin φ| ≤ |(1 : ℝ)| := by
      rw [abs_one]
      exact abs_le.mpr ⟨Real.neg_one_le_sin φ, Real.sin_le_one φ⟩
    have hsinSq : Real.sin φ ^ 2 ≤ 1 := by simpa only [one_pow] using sq_le_sq.mpr hsin
    exact mul_le_of_le_one_right (sq_nonneg δ) hsinSq
  have hdiff : (e.sameGeodeticCoordinates p h).1 - (e.sameGeodeticCoordinates p h).2 = w + z := by
    funext i
    fin_cases i
    · change a ^ 2 * (Real.cos φ * Real.cos lon) / d + h * (Real.cos φ * Real.cos lon) -
        (a + h) * (Real.cos φ * Real.cos lon) = ((a - d) * u) * Real.cos lon + 0
      dsimp only [u]
      field_simp
      ring
    · change a ^ 2 * (Real.cos φ * Real.sin lon) / d + h * (Real.cos φ * Real.sin lon) -
        (a + h) * (Real.cos φ * Real.sin lon) = ((a - d) * u) * Real.sin lon + 0
      dsimp only [u]
      field_simp
      ring
    · change b ^ 2 * Real.sin φ / d + h * Real.sin φ -
        (a + h) * Real.sin φ = (b - d) * v + -(δ * Real.sin φ)
      dsimp only [v, δ]
      field_simp
      ring
  rw [Geometry3.distance_eq_norm_sub, hdiff]
  exact (Geometry3.norm_add_le w z).trans (by linarith)

theorem orthometric_residual_eq {datum : GeodeticDatum} {vertical : VerticalDatum datum}
    (h : OrthometricHeight vertical) (reference supplied : Undulation vertical) :
    |((h.toEllipsoidal reference).toOrthometric supplied).meters - h.meters| =
      |supplied.meters - reference.meters| := by
  change |h.meters + reference.meters - supplied.meters - h.meters| = _
  rw [show h.meters + reference.meters - supplied.meters - h.meters =
    reference.meters - supplied.meters by ring, abs_sub_comm]

theorem primeMeridianRay_cartesian (e : Ellipsoid) (h : ℝ) :
    e.toBodyFixed ⟨Latitude.equator, Longitude.primeMeridian⟩ h =
      Vec3.mk (e.equatorialRadius + h) 0 0 := by
  let a := e.equatorialRadius
  have ha : 0 < a := e.polarRadius_pos.trans_le e.polarRadius_le
  have hd : e.normalDenominator Latitude.equator = a := by
    simp [Ellipsoid.normalDenominator, Latitude.equator, Real.sqrt_sq_eq_abs, abs_of_pos ha, a]
  have hx : a ^ 2 / a = a := by field_simp
  funext i
  fin_cases i
  · change a ^ 2 * (Real.cos 0 * Real.cos 0) / e.normalDenominator Latitude.equator +
      h * (Real.cos 0 * Real.cos 0) = a + h
    simp only [Real.cos_zero, mul_one, hd, hx]
  · change a ^ 2 * (Real.cos 0 * Real.sin 0) / e.normalDenominator Latitude.equator +
      h * (Real.cos 0 * Real.sin 0) = 0
    simp
  · change e.polarRadius ^ 2 * Real.sin 0 / e.normalDenominator Latitude.equator +
      h * Real.sin 0 = 0
    simp

end Silmaril.Proofs.Science.Geodesy
