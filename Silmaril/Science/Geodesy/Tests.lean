module

import Silmaril.Science.Geodesy.Thms

/-! Kernel-checked regressions with synthetic datum and axes. -/

namespace Silmaril.Science.Geodesy

noncomputable section

private def ellipsoid : Ellipsoid := ⟨5, 3, by norm_num, by norm_num⟩
private def datum : GeodeticDatum := ⟨"Synthetic horizontal", "1", ellipsoid⟩
private def vertical : VerticalDatum datum := ⟨"Synthetic vertical", "1"⟩

private def westAntimeridian : Longitude := Longitude.normalize ⟨-Real.pi⟩
private def eastAntimeridian : Longitude := Longitude.normalize ⟨Real.pi⟩

example : westAntimeridian.angle.value = Real.pi := by
  rw [westAntimeridian, Longitude.normalize_antimeridian]
  exact Real.Angle.toReal_pi

example (lat : Latitude .geodetic) (h : ℝ) :
    ellipsoid.toBodyFixed ⟨lat, westAntimeridian⟩ h =
      ellipsoid.toBodyFixed ⟨lat, eastAntimeridian⟩ h := by
  rw [westAntimeridian, eastAntimeridian, Longitude.normalize_antimeridian]

example (lon μ : Longitude) (h : ℝ) :
    ellipsoid.toBodyFixed ⟨Latitude.northPole, lon⟩ h =
      ellipsoid.toBodyFixed ⟨Latitude.northPole, μ⟩ h :=
  ellipsoid.toBodyFixed_congr (p := ⟨Latitude.northPole, lon⟩) (q := ⟨Latitude.northPole, μ⟩)
    ⟨rfl, Or.inr (Or.inl rfl)⟩ h

example (lon μ : Longitude) (h : ℝ) :
    ellipsoid.toBodyFixed ⟨Latitude.southPole, lon⟩ h =
      ellipsoid.toBodyFixed ⟨Latitude.southPole, μ⟩ h :=
  ellipsoid.toBodyFixed_congr (p := ⟨Latitude.southPole, lon⟩) (q := ⟨Latitude.southPole, μ⟩)
    ⟨rfl, Or.inr (Or.inr rfl)⟩ h

example : ellipsoid.toBodyFixed ⟨Latitude.equator, Longitude.primeMeridian⟩ 2 =
    Vec3.mk 7 0 0 := by
  rw [ellipsoid.primeMeridian_cartesian]
  norm_num [ellipsoid]

example : ellipsoid.heightOnPrimeMeridianRay ⟨2, by norm_num⟩ = -3 := by
  norm_num [Ellipsoid.heightOnPrimeMeridianRay, ellipsoid]

example : ellipsoid.toBodyFixed ⟨Latitude.equator, Longitude.primeMeridian⟩ (-5) = 0 := by
  rw [ellipsoid.primeMeridian_cartesian]
  funext i
  fin_cases i <;> norm_num [ellipsoid]

example (p : GeodeticLocation) (h : ℝ) :
    Geometry3.distance (ellipsoid.sameGeodeticCoordinates p h).1
      (ellipsoid.sameGeodeticCoordinates p h).2 ≤ 4 := by
  have hbound := ellipsoid.sameGeodeticCoordinates_distance_le p h
  norm_num [ellipsoid] at hbound
  exact hbound

example (p : GeodeticLocation) (h : ℝ) :
    let e : Ellipsoid := ⟨5, 5, by norm_num, le_rfl⟩
    (e.sameGeodeticCoordinates p h).1 = (e.sameGeodeticCoordinates p h).2 := by
  intro e
  apply (Geometry3.distance_eq_zero_iff _ _).mp
  have hbound := e.sameGeodeticCoordinates_distance_le p h
  simp only [e, sub_self, mul_zero] at hbound
  exact le_antisymm hbound dist_nonneg

example :
    let h : OrthometricHeight vertical := ⟨12⟩
    let supplied : Undulation vertical := ⟨-3⟩
    ((h.toEllipsoidal ⟨-2⟩).toOrthometric supplied).meters = 13 := by
  norm_num [OrthometricHeight.toEllipsoidal, EllipsoidalHeight.toOrthometric]

example (_lat : Latitude .geocentric) (_h : OrthometricHeight vertical) : True := by
  fail_if_success
    have : Latitude .geodetic := _lat
  fail_if_success
    have : EllipsoidalHeight datum := _h
  trivial

end

end Silmaril.Science.Geodesy
