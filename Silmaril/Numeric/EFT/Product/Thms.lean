module

public import Silmaril.Numeric.EFT.Product.Defs
import Silmaril.Proofs.Numeric.EFT.Product.Dekker
import Silmaril.Proofs.Numeric.EFT.Product.Fma

/-! Input-only sufficient conditions for packed binary64 product transforms. -/

public section

namespace Silmaril.Numeric.EFT.Product

open Ieee754 DoubleDouble

variable {a b : Binary64} {e d : ℤ} {x y : ℚ}

/-- The high part is a multiple of 2^(e+27), and the signed low part is at most
half that step. Each needs at most 26 significant bits, including endpoint carries. -/
theorem split_exact (ha : value? a = some x) (hx : Significand e x)
    (he : -1074 ≤ e) (he' : e ≤ 942) :
    ∃ h l, value? (split a).hi = some h ∧ value? (split a).lo = some l ∧
      h + l = x ∧ Multiple (e + 27) h ∧ |h| ≤ (2 : ℚ) ^ (e + 53) ∧
      Multiple e l ∧ |l| ≤ (2 : ℚ) ^ (e + 26) :=
  Proofs.Numeric.EFT.Product.split_exact ha hx he he'

/-- The input windows protect the splitter products. The sum window prevents
product overflow and loss of the finest possible low bit. Subnormal tails are allowed. -/
theorem twoProd_exact (ha : value? a = some x) (hb : value? b = some y)
    (hx : Significand e x) (hy : Significand d y)
    (he : -1074 ≤ e) (he' : e ≤ 942) (hd : -1074 ≤ d) (hd' : d ≤ 942)
    (hl : -1074 ≤ e + d) (hu : e + d ≤ 917) :
    ∃ p, value? (twoProd a b).hi = some p ∧ value? (twoProd a b).lo = some (x * y - p) ∧
      (twoProd a b).toRat? = some (x * y) ∧ |x * y - p| ≤ (2 : ℚ) ^ (e + d + 52) :=
  Proofs.Numeric.EFT.Product.twoProd_exact ha hb hx hy he he' hd hd' hl hu

/-- Decode the implicit leading bit of a normal binary64 word. -/
theorem normal_significand (a : Binary64) (hl : 1 ≤ a.fields.exp) (hu : a.fields.exp < 2047) :
    ∃ x, value? a = some x ∧ Significand ((a.fields.exp : ℤ) - 1075) x :=
  Proofs.Numeric.EFT.Product.normal_significand a hl hu

/-- A sufficient check using only the two biased exponent fields. -/
theorem twoProd_exact_of_fields (a b : Binary64)
    (ha : 1 ≤ a.fields.exp ∧ a.fields.exp ≤ 2017) (hb : 1 ≤ b.fields.exp ∧ b.fields.exp ≤ 2017)
    (hl : 1076 ≤ a.fields.exp + b.fields.exp) (hu : a.fields.exp + b.fields.exp ≤ 3067) :
    ∃ x y, value? a = some x ∧ value? b = some y ∧ (twoProd a b).toRat? = some (x * y) :=
  Proofs.Numeric.EFT.Product.twoProd_exact_of_fields a b ha hb hl hu

/-- Any finite binary64 pair, however computed, lies on the subnormal lattice. -/
theorem pair_multiple {z : DoubleDouble} (hz : z.toRat? = some x) : Multiple (-1074) x :=
  Proofs.Numeric.EFT.Product.pair_multiple hz

/-- FMA needs no splitter headroom. The inputs may be signed zeros or subnormals. -/
theorem twoProdFma_exact (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x * y| ≤ Std.Interchange.binary64.fmt.maxFinite) (hl : Multiple (-1074) (x * y)) :
    ∃ p, value? (twoProdFma a b).hi = some p ∧
      value? (twoProdFma a b).lo = some (x * y - p) ∧
      (twoProdFma a b).toRat? = some (x * y) :=
  Proofs.Numeric.EFT.Product.twoProdFma_exact ha hb hm hl

/-- In the stated finite range, alignment is also necessary. -/
theorem twoProdFma_exact_iff (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x * y| ≤ Std.Interchange.binary64.fmt.maxFinite) :
    (twoProdFma a b).toRat? = some (x * y) ↔ Multiple (-1074) (x * y) := by
  refine ⟨pair_multiple, fun h => ?_⟩
  obtain ⟨_, _, _, hq⟩ := twoProdFma_exact ha hb hm h
  exact hq

end Silmaril.Numeric.EFT.Product
