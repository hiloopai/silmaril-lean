module

import Silmaril.Numeric.Exact.Thms
meta import Silmaril.Numeric.Exact.Defs

open Silmaril.Numeric.Exact

-- Kernel reductions of normalization, signs, positive exponents, and cancellation.
example : Dyadic.ofScaled (-6) (-4) = Dyadic.ofScaled (-3) (-3) := by decide +kernel
example : Decimal.ofScaled 150 (-2) = Decimal.ofScaled 15 (-1) := by decide +kernel
example : (Dyadic.ofScaled 5 3).toRat = 40 := by decide +kernel
example : (Decimal.ofScaled (-7) 2).toRat = -700 := by decide +kernel
example : Decimal.ofScaled 0 (-4) = 0 := by decide +kernel
example : Decimal.ofScaled 125 (-3) * 8 - 1 = 0 := by decide +kernel

example : Dyadic.toDecimal (Dyadic.ofScaled (-3) (-3)) = Decimal.ofScaled (-375) (-3) := by
  decide +kernel

example : Dyadic.ofRat? (-3 / 8) = some (Dyadic.ofScaled (-3) (-3)) := by decide +kernel
example : Decimal.ofRat? (1 / 10) = some (Decimal.ofScaled 1 (-1)) := by decide +kernel
example : Dyadic.ofRat? (1 / 10) = none := by decide +kernel
example : Decimal.ofRat? (1 / 3) = none := by decide +kernel

-- Symbolic clients need neither the representation nor the membership decision procedure.
example (x : Dyadic) : Dyadic.ofRat? (Dyadic.toDecimal x).toRat = some x := by simp
example (x y : Dyadic) (z : Decimal) :
    (Dyadic.toDecimal (x * y) + z).toRat = x.toRat * y.toRat + z.toRat := by simp
example (x y z : Decimal) : x * (y + z) = x * y + x * z := mul_add _ _ _

-- Executable regression beyond the binary64 exponent range.
#guard Dyadic.toDecimal (Dyadic.ofScaled 1 (-1200)) == Decimal.ofScaled (5 ^ 1200) (-1200)
#guard Decimal.ofRat? (1 / 5 ^ 1200) == some (Decimal.ofScaled (2 ^ 1200) (-1200))

/-- info: 'Silmaril.Numeric.Exact.Dyadic.toDecimal_ofScaled_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dyadic.toDecimal_ofScaled_neg

/-- info: 'Silmaril.Numeric.Exact.Dyadic.ofRat?_eq_some_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dyadic.ofRat?_eq_some_iff

/-- info: 'Silmaril.Numeric.Exact.Decimal.ofRat?_eq_some_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Decimal.ofRat?_eq_some_iff
