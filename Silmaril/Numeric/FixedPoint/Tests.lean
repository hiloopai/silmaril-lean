module

import Silmaril.Numeric.FixedPoint.Thms

open Silmaril.Numeric.FixedPoint

-- Signed endpoints use the same 16 bits as the underlying two's-complement word.
private def lo : Number .q1_15 := ⟨⟨0x8000#16⟩⟩
private def hi : Number .q1_15 := ⟨⟨0x7fff#16⟩⟩

example : lo.toRat = -1 ∧ hi.toRat = 32767 / 32768 := by decide +kernel
example : Number.ofRat? .q1_15 (-1) = some lo := by decide +kernel
example : Number.ofRat? .q1_15 1 = none := by decide +kernel
example : Number.ofRat? .q1_15 (1 / 3) = none := by decide +kernel
example : (lo.rescale? .q1_31 .towardZero).map Number.raw = some (-2147483648) := by
  decide +kernel

-- Unsigned all-fractional storage, including underflow across zero.
example : (Number.ofRawWrapping .uq0_8 (-1)).toRat = 255 / 256 := by decide +kernel
example : (Number.ofRawSaturating .uq0_8 (-1)).toRat = 0 := by decide +kernel
example : Number.ofRaw? .uq0_8 (-1) = none := by decide +kernel

private def halves : Format := ⟨.i8, 1, by decide⟩
private def whole : Format := ⟨.i4, 0, by decide⟩
private def halfUnits (r : Int) : Number halves := Number.ofRawWrapping halves r

-- Negative ties on both sides of -2. Directed rounding uses the mathematical sign.
example : ((halfUnits (-3)).rescale? whole .nearestTiesToEven).map Number.toRat = some (-2) := by
  decide +kernel
example : ((halfUnits (-5)).rescale? whole .nearestTiesToEven).map Number.toRat = some (-2) := by
  decide +kernel
example : ((halfUnits (-5)).rescale? whole .nearestTiesToAway).map Number.raw = some (-3) := by
  decide +kernel
example : ((halfUnits (-3)).rescale? whole .towardNegative).map Number.raw = some (-2) := by
  decide +kernel
example : ((halfUnits (-3)).rescale? whole .towardPositive).map Number.raw = some (-1) := by
  decide +kernel

-- 7.5 rounds to 8 under nearest-even, just beyond the signed four-bit maximum.
example : ((halfUnits 15).rescale? whole .towardZero).map Number.raw = some 7 := by decide +kernel
example : (halfUnits 15).rescale? whole .nearestTiesToEven = none := by decide +kernel
example : ((halfUnits 15).rescaleWrapping whole .nearestTiesToEven).raw = -8 := by decide +kernel
example : ((halfUnits 15).rescaleSaturating whole .nearestTiesToEven).raw = 7 := by decide +kernel

-- Signed to unsigned at a negative midpoint. Only the rounded coefficient must fit.
private def bit : Format := ⟨.u1, 0, by decide⟩
example : ((halfUnits (-1)).rescale? bit .nearestTiesToEven).map Number.raw = some 0 := by
  decide +kernel
example : (halfUnits (-1)).rescale? bit .nearestTiesToAway = none := by decide +kernel

-- Canonical finite-decimal conversion needs no format-specific decimal model.
example (F : Format) (x : Number F) :
    (Silmaril.Numeric.Exact.Dyadic.toDecimal x.toDyadic).toRat = x.toRat := by simp

/-- info: 'Silmaril.Numeric.FixedPoint.Number.ofRat?_eq_some_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Number.ofRat?_eq_some_iff

/-- info: 'Silmaril.Numeric.FixedPoint.Number.rescale?_nearest_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Number.rescale?_nearest_error

-- Exact decimal input. The two long mantissas straddle the same binary midpoint.
example : (0.100 : Option (Number .q1_15)).map Number.raw = some 3277 := by decide +kernel
example : (2.5000000000000000001 : Option (Number whole)).map Number.raw = some 3 := by
  decide +kernel
example : (2.4999999999999999999 : Option (Number whole)).map Number.raw = some 2 := by
  decide +kernel
example : (1e40 : Option (Number .q1_31)) = none := by decide +kernel
example : (1e-40 : Option (Number .uq0_8)).map Number.raw = some 0 := by decide +kernel
example : (7.5 : Option (Number whole)) = none := by decide +kernel
example : Number.ofScientific? .q1_15 .nearestTiesToEven (-10) (-1) = some lo := by decide +kernel
example : (Number.ofScientific? whole .nearestTiesToEven (-85) (-1)).map Number.raw = some (-8) :=
  by decide +kernel
example : Number.ofScientific? whole .nearestTiesToAway (-85) (-1) = none := by decide +kernel
example : Number.ofScientific? .uq0_8 .towardNegative (-1) (-40) = none := by decide +kernel
example : (Number.ofScientific? .uq0_8 .towardPositive (-1) (-40)).map Number.raw = some 0 := by
  decide +kernel

/-- info: 'Silmaril.Numeric.FixedPoint.Number.ofScientific_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Number.ofScientific_error
