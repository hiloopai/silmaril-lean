module

import Silmaril.Science.Astronomy.Ephemeris.DE440.Thms
meta import Silmaril.Science.Astronomy.Ephemeris.DE440.Defs
import Mathlib.Tactic.NormNum

namespace Silmaril.Science.Astronomy.Ephemeris.DE440.Tests

-- Synthetic records exercise the actual GROUP 1050 offsets.
private def recordAt (start : ℚ) : Record :=
  ⟨(Array.replicate 1018 0).set! 0 start |>.set! 1 (start + 32)
    |>.set! 2 20 |>.set! 16 30
    |>.set! 30 40 |>.set! 31 5 |>.set! 32 2
    |>.set! 72 54 |>.set! 73 4
    |>.set! 156 71 |>.set! 157 7⟩

private def firstRecord : Record := recordAt header.startJD
private def followingRecord : Record := recordAt (header.startJD + 32)

#guard firstRecord.component? .mercury 2 ⟨header.startJD⟩ = some 37
#guard firstRecord.component? .mercury 2 ⟨header.startJD + 4⟩ = some 38

-- At the first 8-day boundary use the new subinterval at -1, which gives 50.
#guard firstRecord.component? .mercury 2 ⟨header.startJD + 8⟩ = some 50
#guard firstRecord.component? .mercury 2 ⟨header.startJD + 32⟩ = none
#guard followingRecord.component? .mercury 2 ⟨header.startJD + 32⟩ = some 37
#guard firstRecord.component? .mercury 2 ⟨header.startJD - 1⟩ = none

-- At the sole inclusive right endpoint use the last polynomial at +1.
#guard (recordAt (header.endJD - 32)).component? .mercury 2 ⟨header.endJD⟩ = some 78
#guard (recordAt (header.startJD + 1)).component? .mercury 2 ⟨header.startJD + 2⟩ = none
#guard (⟨#[]⟩ : Record).component? .mercury 0 ⟨header.startJD⟩ = none

example : (TDBJulianDate.mk (23185355 / 10)).toEpoch.days = -(266019 / 2 : ℝ) := by
  rw [TDBJulianDate.toEpoch_days]
  norm_num

example :
    firstRecord.barycentricPosition? .mercury ⟨header.startJD⟩ = some (vec3 20 30 37) := by
  apply Record.barycentricPosition_of_components <;> decide +kernel

example :
    firstRecord.barycentricPosition? .moonGeocentric ⟨header.startJD⟩ = none :=
  Record.barycentricPosition_geocentricMoon_none _ _

private def coefficients : List ℚ := [4, 6, 9]
private def deltas : List ℚ := [1, 0, -2]

-- At zero, T₂ = -1. The two nonzero perturbations both increase the value.
#guard |Chebyshev.evaluate (List.zipWith (· + ·) coefficients deltas) 0 -
  Chebyshev.evaluate coefficients 0| = 3

example :
    |Chebyshev.evaluate (List.zipWith (· + ·) coefficients deltas) 0 -
      Chebyshev.evaluate coefficients 0| ≤ (deltas.map abs).sum :=
  Chebyshev.evaluate_add_error_le 0 (by norm_num) coefficients deltas (by decide)

end Silmaril.Science.Astronomy.Ephemeris.DE440.Tests
