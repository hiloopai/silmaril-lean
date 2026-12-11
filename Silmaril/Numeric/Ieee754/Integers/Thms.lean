module

public import Silmaril.Numeric.Ieee754.Integers.Defs
public import Silmaril.Numeric.Ieee754.Defs
import Silmaril.Proofs.Numeric.Ieee754.Integers

/-! # Exact and safe integers, including the first rounding collision -/

public section

namespace Silmaril.Numeric.Ieee754

namespace Std.BinFormat

variable (f : BinFormat)

/-- All finite integer magnitudes, including the spaced values beyond the unit-step range. -/
theorem integerExact_iff (z : ℤ) :
    f.IntegerExact z ↔ (z.natAbs : ℚ) ≤ f.maxFinite ∧
      ∃ k s : ℕ, k < 2 ^ f.prec ∧ z.natAbs = k * 2 ^ s :=
  Proofs.Numeric.Ieee754.Integers.integerExact_iff f z

/-- In this binade the spacing is exactly `2^s`, subject to the finite cutoff. -/
theorem integerExact_iff_dvd (z : ℤ) (s : ℕ)
    (hl : 2 ^ (f.prec - 1 + s) ≤ z.natAbs) (hu : z.natAbs < 2 ^ (f.prec + s)) :
    f.IntegerExact z ↔ (z.natAbs : ℚ) ≤ f.maxFinite ∧ 2 ^ s ∣ z.natAbs :=
  Proofs.Numeric.Ieee754.Integers.integerExact_iff_dvd f z s hl hu

theorem integerExact_of_le (he : f.prec ≤ f.emax) {z : ℤ} (hz : z.natAbs ≤ 2 ^ f.prec) :
    f.IntegerExact z :=
  Proofs.Numeric.Ieee754.Integers.integerExact_of_le f he hz

/-- The longest centered interval consisting entirely of finite exact integers. -/
theorem exact_radius_iff (he : f.prec ≤ f.emax) (r : ℕ) :
    (∀ z : ℤ, z.natAbs ≤ r → f.IntegerExact z) ↔ r ≤ 2 ^ f.prec :=
  Proofs.Numeric.Ieee754.Integers.exact_radius_iff f he r

/-- Requiring exact unit neighbors removes the two endpoints. -/
theorem integerSafe_iff (he : f.prec ≤ f.emax) (z : ℤ) :
    f.IntegerSafe z ↔ z.natAbs < 2 ^ f.prec :=
  Proofs.Numeric.Ieee754.Integers.integerSafe_iff f he z

theorem not_integerExact_succ {z : ℤ} (hz : z.natAbs = 2 ^ f.prec + 1) :
    ¬ f.IntegerExact z :=
  Proofs.Numeric.Ieee754.Integers.not_integerExact_succ f hz

theorem integerExact_add_two (he : f.prec ≤ f.emax) {z : ℤ} (hz : z.natAbs = 2 ^ f.prec + 2) :
    f.IntegerExact z :=
  Proofs.Numeric.Ieee754.Integers.integerExact_add_two f he hz

end Std.BinFormat

namespace Binary

variable {F : Std.Interchange}

/-- Integer conversion in any direction recovers the sign and magnitude without flags. -/
theorem ofRatWith_integer (m : RoundingMode) {z : ℤ} (h : F.fmt.IntegerExact z) :
    (ofRatWith (F := F) m z).value.datum = .fin (decide (z < 0)) z.natAbs ∧
    (ofRatWith (F := F) m z).flags = {} :=
  Proofs.Numeric.Ieee754.Integers.ofRatWith_integer m h

theorem integerExact_iff_inexact_false (m : RoundingMode) (z : ℤ) :
    F.fmt.IntegerExact z ↔ (ofRatWith (F := F) m z).flags.inexact = false :=
  Proofs.Numeric.Ieee754.Integers.integerExact_iff_inexact_false m z

/-- Injectivity when both integer inputs are exact, even for isolated larger values. -/
theorem ofRatWith_integer_inj (m : RoundingMode) {a b : ℤ}
    (ha : F.fmt.IntegerExact a) (hb : F.fmt.IntegerExact b)
    (h : (ofRatWith (F := F) m a).value = (ofRatWith (F := F) m b).value) : a = b :=
  Proofs.Numeric.Ieee754.Integers.ofRatWith_integer_inj m ha hb h

/-- The second integer is unrestricted. Only the packed values are compared. -/
theorem ofRatWith_safe_unique (he : F.fmt.prec ≤ F.fmt.emax) {a b : ℤ}
    (ha : F.fmt.IntegerSafe a)
    (h : (ofRatWith (F := F) .nearestTiesToEven a).value =
      (ofRatWith (F := F) .nearestTiesToEven b).value) : a = b :=
  Proofs.Numeric.Ieee754.Integers.ofRatWith_safe_unique he ha h

/-- With either sign, the first missing integer rounds back to the exact endpoint. -/
theorem ofRatWith_boundary_collision (he : F.fmt.prec ≤ F.fmt.emax) (s : Bool) :
    (ofRatWith (F := F) .nearestTiesToEven (Std.signed s (2 ^ F.fmt.prec + 1))).value =
    (ofRatWith (F := F) .nearestTiesToEven (Std.signed s (2 ^ F.fmt.prec))).value :=
  Proofs.Numeric.Ieee754.Integers.ofRatWith_boundary_collision he s

/-- Maximal centered interval where no other integer can produce the same packed value. -/
theorem unique_radius_iff (he : F.fmt.prec ≤ F.fmt.emax) (r : ℕ) :
    (∀ a b : ℤ, a.natAbs ≤ r →
      (ofRatWith (F := F) .nearestTiesToEven a).value =
        (ofRatWith (F := F) .nearestTiesToEven b).value → a = b) ↔ r < 2 ^ F.fmt.prec :=
  Proofs.Numeric.Ieee754.Integers.unique_radius_iff he r

end Binary
end Silmaril.Numeric.Ieee754
