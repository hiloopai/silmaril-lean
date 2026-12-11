module

public import Silmaril.Numeric.Superaccumulator.Rounding.Defs
public import Silmaril.Numeric.Superaccumulator.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Rounding.Magnitude
import Silmaril.Proofs.Numeric.Superaccumulator.Rounding.Delivery

/-! # Exact agreement with single IEEE rounding and packed delivery -/

public section

namespace Silmaril.Numeric.Superaccumulator.Rounding

open Ieee754 Ieee754.Std

theorem less_eq (x y : Magnitude) : x.less y = decide (x.value < y.value) :=
  Proofs.Numeric.Superaccumulator.Rounding.less_eq x y

/-- Both gradual and unbounded grids, including every directed and tie rule. -/
theorem roundAt_eq (g : Grid) (mode : RoundingMode) (neg : Bool) (x : Magnitude)
    (hx : x.coeff ≠ 0) :
    (roundAt mode neg x (target g x)).1.value = g.roundMagQ mode neg x.value :=
  Proofs.Numeric.Superaccumulator.Rounding.roundAt_eq g mode neg x hx

theorem lost_eq (mode : RoundingMode) (neg : Bool) (x : Magnitude) (q : ℤ) :
    (roundAt mode neg x q).2 = decide ((roundAt mode neg x q).1.value ≠ x.value) :=
  Proofs.Numeric.Superaccumulator.Rounding.lost_eq mode neg x q

/-- Recomputing the packing quantum after a carry discards no nonzero bits. -/
theorem normalization_exact (F : Interchange) (mode : RoundingMode) (neg : Bool)
    (x : Magnitude) (hx : x.coeff ≠ 0) :
    let r := (roundAt mode neg x (target F.fmt.grid x)).1
    let q := target F.fmt.grid r
    r.numAt q % r.denAt q = 0 :=
  Proofs.Numeric.Superaccumulator.Rounding.normalization_exact F mode neg x hx

theorem finiteFields_eq (F : Interchange) (neg : Bool) (r : Magnitude) :
    finiteFields F neg r = F.encode (.fin neg r.value) :=
  Proofs.Numeric.Superaccumulator.Rounding.finiteFields_eq F neg r

theorem tinyAfter_eq (F : Interchange) (mode : RoundingMode) (neg : Bool) (x : Magnitude)
    (hx : x.coeff ≠ 0) :
    tinyAfter F mode neg x (roundAt mode neg x (target F.fmt.grid x)).1 =
      decide (F.fmt.gridUnbounded.roundMagQ mode neg x.value < 2 ^ F.fmt.emin) :=
  Proofs.Numeric.Superaccumulator.Rounding.tinyAfter_eq F mode neg x hx

/-- Includes signed zero, subnormal results, overflow and all status flags. -/
theorem numeric_eq (F : Interchange) (mode : RoundingMode) (neg : Bool) (x : Magnitude) :
    numeric F mode neg x = Binary.deliver F mode (.num neg x.value) :=
  Proofs.Numeric.Superaccumulator.Rounding.numeric_eq F mode neg x

variable {F : Interchange} {k : Kind}

/-- Bit and flag equality for arbitrary totals and summaries, including merged states. -/
theorem finish_eq (a : State F k) (mode : RoundingMode) : finish a mode = a.finish mode :=
  Proofs.Numeric.Superaccumulator.Rounding.finish_eq a mode

theorem sumWith_eq (mode : RoundingMode) (xs : List (Binary F)) :
    sumWith mode xs = Binary.deliver F mode (reference mode (xs.map scalarSpec)) :=
  (finish_eq (sumState xs) mode).trans (Superaccumulator.sumWith_eq mode xs)

theorem dotWith_eq (mode : RoundingMode) (xs : List (Binary F × Binary F)) :
    dotWith mode xs = Binary.deliver F mode (reference mode (xs.map productSpec)) :=
  (finish_eq (dotState xs) mode).trans (Superaccumulator.dotWith_eq mode xs)

end Silmaril.Numeric.Superaccumulator.Rounding
