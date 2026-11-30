module

public import Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Defs
import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms

/-! Century padding and the reference date in reversed Julian coordinates. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Internal

/-- Compute the complete century-padding term. The reciprocal can fall short by
one at a positive era multiple, where the two quotients give identical padding. -/
theorem julian_eq {rev : Int} (lo : 0 ≤ rev) (hi : rev ≤ 1163050697) :
    julian rev = rev + (4 * rev / 146097) - (4 * rev / 146097) / 4 := by
  let c := (4 * rev) / 146097
  let r := (4 * rev) % 146097
  have hr : 0 ≤ r ∧ r < 146097 := by dsimp [r]; omega
  have identity : 146097 * (rev * 3853261555) =
      140737488355328 * 146097 * c + 140737488355328 * r - 20477 * rev := by
    dsimp only [c, r]
    omega
  change rev - (rev * 3853261555 / 140737488355328) / 4 +
    rev * 3853261555 / 140737488355328 = rev + c - c / 4
  by_cases zero : r = 0 ∧ rev ≠ 0
  · have hc : c % 4 = 0 := by
      have := zero.1
      dsimp only [c, r] at *
      omega
    have hc' : rev * 3853261555 / 140737488355328 = c - 1 := by
      rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 140737488355328)]
      obtain ⟨_, _⟩ := zero
      omega
    rw [hc']
    omega
  · suffices rev * 3853261555 / 140737488355328 = c by rw [this]; omega
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 140737488355328)]
    omega

/-- The phase depends on the reverse day modulo four Julian years. -/
@[expose] def forwardYear (r : Int) : Int := (4 * (1460 - r) + 3) / 1461

@[expose] def forwardOrdinal (r : Int) : Int := 1460 - r - (1461 * forwardYear r) / 4

@[expose] def forwardMonth (r : Int) : Int := (5 * forwardOrdinal r + 2) / 153

@[expose] def civilMonth (r : Int) : Int := forwardMonth r + 3 - 12 * (forwardMonth r / 10)

@[expose] def civilDay (r : Int) : Int := forwardOrdinal r - (153 * forwardMonth r + 2) / 5 + 1

@[expose] def civilBump (r : Int) : Int := forwardMonth r / 10

/-- Remove the century padding by comparing to the common mathematical decoder. -/
theorem civil_eq (p : Profile) (day : Int)
    (hRev : 0 ≤ p.dayShift - day) (hMax : p.dayShift - day ≤ 1163050697) :
    let j := julian (p.dayShift - day)
    let r := j % 1461
    CivilDate.ofEpochDay day =
      ⟨p.yearShift - 4 * (j / 1461) - 4 + forwardYear r + civilBump r,
        (civilMonth r).toNat, (civilDay r).toNat⟩ := by
  let rev := p.dayShift - day
  let j := julian rev
  let a := day + DateConversionReferences.Boost.unixJulianDay + 32044
  let E := p.eras + 12
  let n := 146100 * E - 1 - j
  let k := (4 * rev) / 146097
  let b := (4 * a + 3) / 146097
  let c := a - 146097 * b / 4
  let y := (4 * n + 3) / 1461
  let d := (4 * c + 3) / 1461
  let q := j / 1461
  let r := j % 1461
  have ha : a = 146097 * E - 1 - rev := by
    dsimp [a, E, rev, Profile.dayShift, DateConversionReferences.Boost.unixJulianDay]
    omega
  have hb : b = 4 * E - 1 - k := by dsimp only [b, k]; omega
  have hn : c = n - 36525 * b := by
    have hj : j = rev + k - k / 4 := julian_eq hRev hMax
    have hb4 : b / 4 = E - 1 - k / 4 := by omega
    have hcent : (146097 * b) / 4 = 36525 * b - b + b / 4 := by omega
    dsimp only [c, n]
    omega
  have hd : d = y - 100 * b := by dsimp only [d, y]; omega
  have hy : y = 400 * E - 4 * q - 4 + forwardYear r := by
    have hsplit : j = 1461 * q + r := by dsimp only [q, r]; omega
    dsimp only [y, n, forwardYear]
    omega
  have he : c - 1461 * d / 4 = forwardOrdinal r := by
    have hn' : n = 1461 * (100 * E - q - 1) + (1460 - r) := by
      dsimp only [n, q, r]
      omega
    have div : (1461 * d) / 4 =
        1461 * (100 * E - q - 1 - 25 * b) + (1461 * forwardYear r) / 4 := by omega
    dsimp only [forwardOrdinal]
    omega
  rw [← DateConversionReferences.Boost.decode_exact]
  change (⟨100 * b + d - 4800 + ((5 * (c - 1461 * d / 4) + 2) / 153) / 10,
    (((5 * (c - 1461 * d / 4) + 2) / 153) + 3 -
      12 * (((5 * (c - 1461 * d / 4) + 2) / 153) / 10)).toNat,
    (c - 1461 * d / 4 - (153 * ((5 * (c - 1461 * d / 4) + 2) / 153) + 2) / 5 + 1).toNat⟩
      : CivilDate) =
    ⟨p.yearShift - 4 * q - 4 + forwardYear r + civilBump r,
      (civilMonth r).toNat, (civilDay r).toNat⟩
  rw [he]
  change (⟨100 * b + d - 4800 + civilBump r, (civilMonth r).toNat, (civilDay r).toNat⟩
      : CivilDate) = _
  congr 1
  dsimp only [Profile.yearShift, E] at hy ⊢
  omega

end Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2
