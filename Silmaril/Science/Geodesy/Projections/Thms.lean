module

public import Silmaril.Science.Geodesy.Projections.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Silmaril.Proofs.Science.Geodesy.Projections.Laws

public section

namespace Silmaril.Science.Geodesy.Projections

/-- The canonical lift is in the half-open interval with western edge `−π`. -/
theorem longitudeOffset_mem (centralMeridian longitude : ℝ) :
    longitudeOffset centralMeridian longitude ∈ Set.Ico (-Real.pi) Real.pi :=
  Proofs.Science.Geodesy.Projections.longitudeOffset_mem centralMeridian longitude

/-- An offset already in the canonical interval is preserved. -/
theorem longitudeOffset_eq_sub_of_mem {centralMeridian longitude : ℝ}
    (h : longitude - centralMeridian ∈ Set.Ico (-Real.pi) Real.pi) :
    longitudeOffset centralMeridian longitude = longitude - centralMeridian :=
  Proofs.Science.Geodesy.Projections.longitudeOffset_eq_sub_of_mem h

/-- The canonical lift depends on longitude modulo whole turns. -/
theorem longitudeOffset_add_turns (centralMeridian longitude : ℝ) (turns : ℤ) :
    longitudeOffset centralMeridian (longitude + turns • (2 * Real.pi)) =
      longitudeOffset centralMeridian longitude :=
  Proofs.Science.Geodesy.Projections.longitudeOffset_add_turns centralMeridian longitude turns

/-- At the opposing meridian, use `−π` as the offset. -/
theorem longitudeOffset_antimeridian (centralMeridian : ℝ) :
    longitudeOffset centralMeridian (centralMeridian + Real.pi) = -Real.pi :=
  Proofs.Science.Geodesy.Projections.longitudeOffset_antimeridian centralMeridian

/-- The Mercator northing derivative per radian of latitude is `R sec φ`. -/
theorem hasDerivAt_mercatorNorthing (radius : ℝ) {latitude : ℝ}
    (h : MercatorLatitude latitude) :
    HasDerivAt (mercatorNorthing radius) (radius * mercatorScale latitude) latitude :=
  Proofs.Science.Geodesy.Projections.hasDerivAt_mercatorNorthing radius h

/-- Mercator's differential on a longitude lift at an interior latitude. -/
theorem hasFDerivAt_mercator (radius : ℝ) {p : ℝ × ℝ} (h : MercatorLatitude p.2) :
    HasFDerivAt (mercator radius)
      (cylindricalDifferential radius (radius * mercatorScale p.2)) p :=
  Proofs.Science.Geodesy.Projections.hasFDerivAt_mercator radius h

/-- On a positive-radius sphere the differential scales every tangent length
by `sec φ` and preserves angles. This is the squared inner-product identity. -/
theorem mercator_tangent_inner (radius : ℝ) {p : ℝ × ℝ} (h : MercatorLatitude p.2)
    (u v : ℝ × ℝ) :
    planeTangentInner (fderiv ℝ (mercator radius) p u) (fderiv ℝ (mercator radius) p v) =
      mercatorScale p.2 ^ 2 * sphereTangentInner radius p.2 u v :=
  Proofs.Science.Geodesy.Projections.mercator_tangent_inner radius h u v

/-- Uniform linear scale bounds on any symmetric band strictly inside the poles. -/
theorem mercatorScale_bounds {latitude cutoff : ℝ} (hCutoff : cutoff < Real.pi / 2)
    (h : |latitude| ≤ cutoff) :
    1 ≤ mercatorScale latitude ∧ mercatorScale latitude ≤ mercatorScale cutoff :=
  Proofs.Science.Geodesy.Projections.mercatorScale_bounds hCutoff h

/-- On a fixed longitude lift, planar Mercator distance is at most `sec cutoff`
times the meridian arc length `R |φ₂ − φ₁|` between latitudes in the band. -/
theorem mercator_meridional_dist_le {radius cutoff φ₁ φ₂ : ℝ} (hRadius : 0 < radius)
    (hCutoff : cutoff < Real.pi / 2) (h₁ : |φ₁| ≤ cutoff) (h₂ : |φ₂| ≤ cutoff) :
    |mercatorNorthing radius φ₂ - mercatorNorthing radius φ₁| ≤
      mercatorScale cutoff * (radius * |φ₂ - φ₁|) :=
  Proofs.Science.Geodesy.Projections.mercator_meridional_dist_le hRadius hCutoff h₁ h₂

/-- Lambert's differential, including the smooth formula at the polar edges. -/
theorem hasFDerivAt_lambert (radius : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (lambert radius) (cylindricalDifferential radius (radius * Real.cos p.2)) p :=
  Proofs.Science.Geodesy.Projections.hasFDerivAt_lambert radius p

/-- The signed map Jacobian equals the sphere's area density `R² cos φ` in the
lifted chart. The ratio is one in the interior for positive radius. -/
theorem lambert_jacobian (radius : ℝ) (p : ℝ × ℝ) :
    coordinateJacobian (fderiv ℝ (lambert radius) p) = sphereAreaDensity radius p.2 :=
  Proofs.Science.Geodesy.Projections.lambert_jacobian radius p

/-- At either polar edge the lifted area element vanishes. -/
theorem lambert_pole_jacobian (radius longitude : ℝ) :
    coordinateJacobian (fderiv ℝ (lambert radius) (longitude, Real.pi / 2)) = 0 ∧
      coordinateJacobian (fderiv ℝ (lambert radius) (longitude, -(Real.pi / 2))) = 0 :=
  Proofs.Science.Geodesy.Projections.lambert_pole_jacobian radius longitude

end Silmaril.Science.Geodesy.Projections
