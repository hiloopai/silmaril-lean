module

import Silmaril.Numeric.Expansion.Thms

/-! Executable witnesses with a 3-bit nearest-even grid and gradual underflow.
The least positive magnitude is 1/16, the largest is 14. -/

namespace Silmaril.Numeric.Expansion

open Silmaril.Numeric.Ieee754

private def fmt : Std.BinFormat := { prec := 3, emax := 3 }

private def low (q : ℚ) : ℤ := (q.num.trailingZeros : ℤ) - q.den.log2
private def high (q : ℚ) : ℤ := (q.num.natAbs.log2 : ℤ) + 1 - q.den.log2

private abbrev Word := {q : ℚ // FitsAt q (low q) (high q)}

private def w (q : ℚ) (h : FitsAt q (low q) (high q) := by decide +kernel) : Word := ⟨q, h⟩

private def bands : Bands Word := ⟨fun x => low x.val, fun x => high x.val⟩

private def rn? (q : ℚ) : Option Word :=
  let neg := decide (q < 0)
  let y := Std.signed neg (Precision.nearest fmt neg |q|)
  if |y| > fmt.maxFinite then none
  else if h : FitsAt y (low y) (high y) then some ⟨y, h⟩ else none

private def split? (q : ℚ) : Option (Pair Word) := do
  let h ← rn? q
  return ⟨h, ← rn? (q - h.val)⟩

private def candidate : Ops Word where
  val := Subtype.val
  zero := w 0
  twoSum x y := split? (x.val + y.val)
  twoProduct x y := split? (x.val * y.val)

private def toy := checked candidate bands

-- A downstream consumer can use the sign theorem without evaluating the exact product.
example (xs ys zs : List Word) (h : product? toy xs ys = some zs) :
    value toy xs * value toy ys < 0 ↔ toy.val (leading toy zs) < 0 := by
  rw [← product_value (o := toy) (checked_sumExact candidate bands) (checked_productExact candidate bands) h]
  have hn : Normal toy bands zs := product_normal (checked_sumSeparated candidate bands) h
  exact (leading_sign (o := toy) (b := bands) (fun x => x.property) rfl hn).1

-- Both midpoint parities, cancellation across words, and an empty exact zero.
example : grow? toy [w 8] (w 1) = some [w 1, w 8] := by decide +kernel
example : grow? toy [w 10] (w 1) = some [w (-1), w 12] := by decide +kernel
example : grow? toy [w (-1), w 12] (w (-12)) = some [w (-1)] := by decide +kernel
example : sum? toy [w 1, w 8] [w (-1), w (-8)] = some [] := by decide +kernel
example : grow? toy [] (w 0) = some [] := by decide +kernel

-- Residuals from separate products combine to the least subnormal.
example : scale? toy [w (1/8), w (5/4)] (w (3/2)) = some [w (1/16), w 2] := by decide +kernel
example : product? toy [w (1/4), w 2] [w (-1/4), w 2] =
    some [w (-1/16), w 4] := by decide +kernel
example : product? toy [] [w 14] = some [] := by decide +kernel

-- A descending exact join and a nonzero residual. Also handle unordered cancellation.
example : compress? toy [w (1/16), w (1/8), w 8] = some [w (3/16), w 8] := by decide +kernel
example : compress? toy [w 8, w 0, w (-8)] = some [] := by decide +kernel
example : compress? toy [] = some [] := by decide +kernel
example : Normal toy bands [w 1, w 2, w (-4)] := by decide +kernel
example : ¬Normal toy bands [w 1, w 3] := by decide +kernel

-- Same-sign residuals attain the radius. Cancellation can make the estimate zero.
example : estimate? toy [w (1/16), w 1, w 8] = some (w 8, 17/16) := by decide +kernel
example : estimate? toy [w 1, w 8, w (-8)] = some (w 0, 1) := by decide +kernel
example : estimate? toy [] = some (w 0, 0) := by decide +kernel

-- Overflow at a midpoint. Either the whole product or only its residual can underflow.
example : grow? toy [w 14] (w 1) = none := by decide +kernel
example : scale? toy [w (1/16)] (w (1/2)) = none := by decide +kernel
example : scale? toy [w (5/16)] (w (5/4)) = none := by decide +kernel
example : estimate? toy [w 14, w 2, w (-2)] = none := by decide +kernel

-- Exact pair equality alone does not ensure nonoverlap.
private def overlapping : Ops Word :=
  { candidate with twoSum := fun x y => some ⟨x, y⟩ }

example : SumExact overlapping := fun _ _ _ h => by cases h; rfl
example : (checked overlapping bands).twoSum (w 1) (w 1) = none := by decide +kernel

end Silmaril.Numeric.Expansion
