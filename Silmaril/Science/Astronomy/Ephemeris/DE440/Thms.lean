module

public import Silmaril.Science.Astronomy.Ephemeris.DE440.Defs
import Silmaril.Proofs.Science.Astronomy.Ephemeris.DE440.Error

public section

namespace Silmaril.Science.Astronomy.Ephemeris.DE440

/-- The epoch bridge only changes the origin, on the same TDB axis. -/
theorem TDBJulianDate.toEpoch_days (date : TDBJulianDate) :
    date.toEpoch.days = (date.jd : ℝ) - 2451545 := by
  simp [TDBJulianDate.toEpoch]

theorem Record.barycentricPosition_of_components (record : Record) (series : PositionSeries)
    (date : TDBJulianDate) (hCentre : series.centre = .solarSystemBarycentre) {x y z : ℚ}
    (hx : record.component? series 0 date = some x) (hy : record.component? series 1 date = some y)
    (hz : record.component? series 2 date = some z) :
    record.barycentricPosition? series date = some (vec3 (x : ℝ) (y : ℝ) (z : ℝ)) := by
  simp [Record.barycentricPosition?, hCentre, hx, hy, hz]

theorem Record.barycentricPosition_geocentricMoon_none (record : Record) (date : TDBJulianDate) :
    record.barycentricPosition? .moonGeocentric date = none := rfl

/-- At a common normalized argument, coefficient perturbations change
the component by at most the sum of their absolute magnitudes. -/
theorem Chebyshev.evaluate_add_error_le (x : ℚ) (hx : |x| ≤ 1)
    (coefficients perturbations : List ℚ) (sameLength : coefficients.length = perturbations.length) :
    |evaluate (List.zipWith (· + ·) coefficients perturbations) x - evaluate coefficients x| ≤
      (perturbations.map abs).sum :=
  Proofs.Science.Astronomy.Ephemeris.DE440.evaluate_add_error_le x hx
    coefficients perturbations sameLength

end Silmaril.Science.Astronomy.Ephemeris.DE440
