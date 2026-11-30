module

import Silmaril.Science.Astronomy.Solar.Thms

open Silmaril.Science.Astronomy Silmaril.Science.Astronomy.Solar
open scoped ComplexConjugate

-- On the negative x-axis the chosen representative is +π.
example : rightAscension (vec3 (-1) 0 0) = some Real.pi := by
  change atan2? 0 (-1) = some Real.pi
  have h : (⟨-1, 0⟩ : ℂ) = -1 := by
    apply Complex.ext <;> simp
  simp [atan2?, h, Complex.arg_neg_one]

-- RA and sidereal hour angle both exclude the celestial pole.
example (sidereal : ℝ) : hourAngle sidereal (vec3 0 0 1) = none := by
  have h : xy (vec3 0 0 1) = 0 := rfl
  simp [hourAngle, h, phase, atan2?]

-- North through east is the positive azimuth direction.
example : azimuth (vec3 1 0 0) = some (Real.pi / 2) := by
  change atan2? 1 0 = some (Real.pi / 2)
  simp [atan2?, show (⟨0, 1⟩ : ℂ) = Complex.I by rfl, Complex.arg_I]

-- Zenith has a valid altitude and an undefined azimuth.
example : altitude (vec3 0 0 1) = some (Real.pi / 2) := by
  change atan2? 1 ‖(0 : ℂ)‖ = some (Real.pi / 2)
  simp [atan2?, show (⟨0, 1⟩ : ℂ) = Complex.I by rfl, Complex.arg_I]

example : azimuth (vec3 0 0 1) = none := by
  change atan2? 0 0 = none
  simp [atan2?]

-- At zero sidereal angle and latitude, the equinox ray is overhead.
example : horizonDirection 0 (meridianDirection 0 (eclipticDirection 0)) = vec3 0 0 1 := by
  have hc : unitCircle 0 = 1 := by apply Complex.ext <;> simp [unitCircle]
  have he : eclipticDirection 0 = vec3 1 0 0 := by simp [eclipticDirection]
  rw [he]
  simp only [horizonDirection, meridianDirection, neg_zero, hc, one_mul]
  rfl

-- A positive local sidereal angle produces a westward hour angle.
example : hourAngle (Real.pi / 2) (vec3 1 0 0) = some (Real.pi / 2) := by
  have hc : unitCircle (Real.pi / 2) = Complex.I := by
    apply Complex.ext <;> simp [unitCircle]
  have hxy : xy (vec3 1 0 0) = 1 := rfl
  simp [hourAngle, hxy, hc, phase, atan2?, show (⟨0, 1⟩ : ℂ) = Complex.I by rfl, Complex.arg_I]
