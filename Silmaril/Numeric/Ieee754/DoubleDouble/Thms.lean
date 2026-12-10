module

public import Silmaril.Numeric.Ieee754.DoubleDouble.Defs
import Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.Transform

/-! Exact transforms and finite arithmetic on pairs of binary64 words. -/

public section

namespace Silmaril.Numeric.Ieee754.DoubleDouble

local notation "fmt64" => Std.Interchange.binary64.fmt

/-- The interpretation is defined precisely on pairs of finite words. -/
theorem toRat?_eq_some_iff {x : DoubleDouble} {q : ℚ} :
    x.toRat? = some q ↔ ∃ h l, value? x.hi = some h ∧ value? x.lo = some l ∧ h + l = q :=
  Proofs.Numeric.Ieee754.DoubleDouble.toRat?_eq_some_iff

/-- Every finite pair has an exact dyadic value, even before normalization. -/
theorem dyadic_value (x : DoubleDouble) : x.toDyadic?.map Dyadic.toRat = x.toRat? :=
  Proofs.Numeric.Ieee754.DoubleDouble.dyadic_value x

theorem decimal_value (x : DoubleDouble) : x.toDecimal?.map Exact.Decimal.toRat = x.toRat? := by
  rw [toDecimal?, Option.map_map]
  exact dyadic_value x

/-- A sufficient range condition for the high rounding. -/
theorem rn_finite_of_le {q : ℚ} (hq : |q| ≤ (fmt64).maxFinite) : ∃ h, value? (rn q) = some h :=
  Proofs.Numeric.Ieee754.DoubleDouble.rn_finite_of_le hq

/-- A signed error is the magnitude error on the shared pre-overflow grid. -/
theorem round_spec {q h : ℚ} (hh : value? (rn q) = some h) :
    (fmt64).grid.RoundMag .nearestTiesToEven (decide (q < 0)) |q| |h| ∧
      |h| ≤ (fmt64).maxFinite ∧ |q - h| = abs (|q| - |h|) :=
  Proofs.Numeric.Ieee754.DoubleDouble.round_spec hh

/-- Nearest-even sum residuals fit on the same grid, before testing for overflow. -/
theorem sum_residual_rep {g : Std.Grid} {a b r : ℚ} {s : Bool} (hp : 1 ≤ g.prec)
    (ha : g.Rep |a|) (hb : g.Rep |b|) (hr : g.RoundMag .nearestTiesToEven s |a + b| r) :
    g.Rep (abs (|a + b| - r)) :=
  Proofs.Numeric.Ieee754.DoubleDouble.sum_residual_rep hp ha hb hr

/-- The low round is exact, with no ordering or normality assumption on the operands. -/
theorem normalize_exact {x : DoubleDouble} {q h : ℚ}
    (hx : x.toRat? = some q) (hh : value? (rn q) = some h) :
    let z := DoubleDouble.mk (rn q) (rn (q - h))
    x.normalize? = some z ∧ value? z.lo = some (q - h) ∧ z.toRat? = some q ∧ z.Normalized :=
  Proofs.Numeric.Ieee754.DoubleDouble.normalize_exact hx hh

/-- Successful normalization preserves value and is bitwise idempotent. -/
theorem normalize_spec {x z : DoubleDouble} (hz : x.normalize? = some z) :
    z.toRat? = x.toRat? ∧ z.Normalized ∧ z.normalize? = some z :=
  Proofs.Numeric.Ieee754.DoubleDouble.normalize_spec hz

/-- Replacing the high word by any grid point cannot decrease the tail magnitude. -/
theorem normalized_nearest {x : DoubleDouble} {h l : ℚ}
    (hn : x.Normalized) (hh : value? x.hi = some h) (hl : value? x.lo = some l)
    {c : ℚ} (hc : (fmt64).grid.Rep |c|) : |l| ≤ |h + l - c| :=
  Proofs.Numeric.Ieee754.DoubleDouble.normalized_nearest hn hh hl hc

/-- The entire addition error comes from the low round, which minimizes residual error.
The witnesses describe the split before the final normalization. -/
theorem add_spec {x y z : DoubleDouble} {a b : ℚ}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : add? x y = some z) :
    z.Normalized ∧ ∃ h l, value? (rn (a + b)) = some h ∧
      value? (rn (a + b - h)) = some l ∧ z.toRat? = some (h + l) ∧
      ∀ c : ℚ, (fmt64).grid.Rep |c| → |h + l - (a + b)| ≤ |a + b - h - c| :=
  Proofs.Numeric.Ieee754.DoubleDouble.add_spec hx hy hz

/-- For successful reference addition, even tiny sums and residuals lie on the binary64 lattice. -/
theorem add_error {x y z : DoubleDouble} {a b : ℚ}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : add? x y = some z) :
    ∃ v, z.toRat? = some v ∧ |v - (a + b)| ≤ (2 : ℚ) ^ (-106 : ℤ) * |a + b| :=
  Proofs.Numeric.Ieee754.DoubleDouble.add_error hx hy hz

/-- Compose two relative error bounds with the same absolute floor. Set η to zero for
pure relative bounds. Instantiation requires bounds on both rounds, including the residual. -/
theorem compose_error {q h l u η : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hη : 0 ≤ η)
    (hh : |q - h| ≤ max (u * |q|) η) (hl : |q - h - l| ≤ max (u * |q - h|) η) :
    |h + l - q| ≤ max (u ^ 2 * |q|) η :=
  Proofs.Numeric.Ieee754.DoubleDouble.compose_error hu hu' hη hh hl

end Silmaril.Numeric.Ieee754.DoubleDouble
