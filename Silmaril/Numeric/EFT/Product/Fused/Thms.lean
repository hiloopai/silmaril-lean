module

public import Silmaril.Numeric.EFT.Product.Fused.Defs
public import Silmaril.Numeric.EFT.Product.Defs
import Silmaril.Proofs.Numeric.EFT.Product.Fused.Lattice
import Silmaril.Proofs.Numeric.EFT.Product.Fused.Packed
import Silmaril.Proofs.Numeric.EFT.Product.Fused.Guard

/-! Exactness criteria for packed TwoProductFMA on every interchange format. -/

public section

namespace Silmaril.Numeric.EFT.Product.Fused

open Ieee754 Silmaril.Numeric.EFT.Add

variable {F : Std.Interchange} {a b : Binary F} {x y h : ℚ}

/-- The two binary64 encodings agree with the existing unguarded transform. -/
theorem twoProd_binary64 (a b : Binary64) :
    DoubleDouble.mk (twoProd a b).hi (twoProd a b).lo = twoProdFma a b := rfl

/-- A finite high word is the nearest-even rounding, even above the exact finite range. -/
theorem mul_rounded (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) : Rounded F.fmt (x * y) h :=
  Proofs.Numeric.EFT.Product.Fused.mul_rounded ha hb hh

/-- An aligned product leaves at most one word of residual, bounded by the rounded high. -/
theorem product_residual {f : Std.BinFormat} (hx : f.grid.Rep |x|) (hy : f.grid.Rep |y|)
    (hr : Rounded f (x * y) h) (hm : Multiple f.qmin (x * y)) :
    f.grid.Rep |x * y - h| ∧ |x * y - h| ≤ |h| :=
  Proofs.Numeric.EFT.Product.Fused.product_residual hx hy hr hm

/-- Alignment is necessary for the sum of any two finite words of the format. -/
theorem sum_multiple {f : Std.BinFormat} (hx : f.grid.Rep |x|) (hy : f.grid.Rep |y|) :
    Multiple f.qmin (x + y) :=
  Proofs.Numeric.EFT.Product.Fused.sum_multiple hx hy

/-- The inexact flag belongs to the FMA alone. No low-word finiteness premise is needed. -/
theorem flag_iff (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) :
    (Binary.fmaWith .nearestTiesToEven a b (-(a * b))).flags.inexact = false ↔
      value? (twoProd a b).lo = some (x * y - h) :=
  Proofs.Numeric.EFT.Product.Fused.flag_iff ha hb hh

/-- With a finite head, alignment is equivalent to all five FMA flags being clear. -/
theorem flags_empty_iff (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) :
    (Binary.fmaWith .nearestTiesToEven a b (-(a * b))).flags = {} ↔ Multiple F.fmt.qmin (x * y) :=
  Proofs.Numeric.EFT.Product.Fused.flags_empty_iff ha hb hh

/-- Unconditional soundness and completeness, including rejection of nonfinite inputs.
The returned bits are the raw transform's. Its high word is rounded and its low word exact. -/
theorem checked?_iff (a b : Binary F) (z : Add.Sum F) :
    checked? a b = some z ↔ z = twoProd a b ∧
      ∃ x y, value? a = some x ∧ value? b = some y ∧ z.Exact (x * y) :=
  Proofs.Numeric.EFT.Product.Fused.checked?_iff a b z

/-- An input-value characterization of the executable guard. The high exponent
must be finite and the exact product aligned to the least subnormal. -/
theorem checked?_aligned_iff (ha : value? a = some x) (hb : value? b = some y) :
    (checked? a b).isSome = true ↔ (a * b).fields.exp ≠ F.expMax ∧ Multiple F.fmt.qmin (x * y) :=
  Proofs.Numeric.EFT.Product.Fused.checked?_aligned_iff ha hb

/-- With finite high, rejection rules out every two-word representation of the product. -/
theorem checked?_possible_iff (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) :
    (checked? a b).isSome = true ↔
      ∃ c d : Binary F, ∃ u v, value? c = some u ∧ value? d = some v ∧ u + v = x * y :=
  Proofs.Numeric.EFT.Product.Fused.checked?_possible_iff ha hb hh

end Silmaril.Numeric.EFT.Product.Fused
