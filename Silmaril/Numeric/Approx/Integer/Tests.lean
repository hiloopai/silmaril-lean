module

import Silmaril.Numeric.Approx.Integer.Formats.Thms

/-! Checks through the public API, including the distinction between
representability, checked success and uniqueness of rounded observations. -/

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

example : ExactIntRange ℝ ⊤ ⊤ := real_intEmbedding.range
example : Function.Injective (fun z : ℤ => (z : ℚ)) := rat_intEmbedding.injective
example (z : ℤ) : NeighborExact Silmaril.Numeric.Exact.Decimal z := decimal_intEmbedding.neighborExact z
example (z : ℤ) : CollisionFree (fun n : ℤ => some (n : Dyadic)) z := dyadic_intEmbedding.collisionFree z

-- Representability alone cannot constrain a conversion.
example : NeighborExact ℚ 0 ∧ IntCollision (fun _ => some (0 : ℚ)) 0 1 :=
  ⟨rat_intEmbedding.neighborExact 0, by decide, (0 : ℚ), rfl, rfl⟩

example : ExactIntRange Binary64 9007199254740992 9007199254740992 :=
  binary_exactIntRange .binary64 (by decide)

-- The carrier changes, while the numerical grid determines the integer image.
example : ¬ ExactInt F32 16777217 := f32_exactIntRange.upper_gap
example : ExactInt F64 9007199254740994 :=
  (f64_exactInt_iff _).mpr (Std.BinFormat.integerExact_add_two _ (by decide) (by decide +kernel))

example : ¬ ExactInt Formats.Supported80 (-18446744073709551617) := supported80_exactIntRange.lower_gap
example : ExactInt Formats.Supported80 18446744073709551618 :=
  (supported80_exactInt_iff _).mpr
    (Std.BinFormat.integerExact_add_two _ (by decide) (by decide +kernel))

example : NeighborExact Formats.Supported80 9007199254740993 ∧ ¬ ExactInt F64 9007199254740993 :=
  ⟨(supported80_neighborExact_iff _).mpr (by decide +kernel), f64_exactIntRange.upper_gap⟩

example (m : RoundingMode) : CollisionFree (binaryInt .binary64 m) (-9007199254740991) := by
  apply binary_collisionFree _ (by decide)
  rw [binary_neighborExact_iff, Std.BinFormat.integerSafe_iff _ (by decide)]
  decide +kernel

example : IntCollision (binaryInt .binary64 .nearestTiesToEven) 9007199254740992 9007199254740993 :=
  (binary_boundary .binary64 (by decide)).1

example : binaryInt .binary64 .towardPositive 9007199254740993 =
    binaryInt .binary64 .towardPositive 9007199254740994 := by decide +kernel

example : ¬ ExactInt Binary64 (-9007199254740993) :=
  (binary_exactIntRange .binary64 (by decide)).lower_gap

example (m : RoundingMode) : RoundTrips (binaryInt .binary64 m) 9007199254740994 := by
  rw [binary_roundTrips, binary_exactInt_iff]
  exact Std.BinFormat.integerExact_add_two _ (by decide) (by decide +kernel)

example : ExactIntRange Decimal32 10000000 10000000 := decimal_exactIntRange .decimal32
example : ExactIntRange Decimal64 (10 ^ 16 : ℕ) (10 ^ 16 : ℕ) := decimal_exactIntRange .decimal64
example : ExactIntRange Decimal128 (10 ^ 34 : ℕ) (10 ^ 34 : ℕ) := decimal_exactIntRange .decimal128

example : ¬ ExactInt Decimal32 10000001 := (decimal_exactIntRange .decimal32).upper_gap

example : ExactInt Decimal32 (-10000010) :=
  (decimal_exactInt_iff .decimal32 _).mpr ⟨1000001, 1, by decide, by decide, by decide⟩

-- Same endpoint, different policy. The missing successor fails checked conversion.
example : CollisionFree (checkedDecimalInt .decimal32) 10000000 ∧
    IntCollision (decimalInt .decimal32 .nearestTiesToEven) 10000000 10000001 :=
  ⟨(decimal_checked_collisionFree _ _).mpr ((decimal_exactIntRange .decimal32).nonneg le_rfl),
    (decimal_boundary .decimal32).1⟩

example : checkedDecimalInt .decimal32 10000001 = none := by decide +kernel

private abbrev q4_4 : FixedPoint.Format := ⟨.i8, 4, by decide⟩

example : ExactIntRange (FixedPoint.Number q4_4) 8 7 := by
  have h := fixed_exactIntRange q4_4
  rw [show fixedLower q4_4 = 8 by decide +kernel, show fixedUpper q4_4 = 7 by decide +kernel] at h
  exact h

example : ExactIntRange (FixedPoint.Number .uq0_8) 0 0 := by
  have h := fixed_exactIntRange .uq0_8
  rw [show fixedLower .uq0_8 = 0 by decide +kernel, show fixedUpper .uq0_8 = 0 by decide +kernel] at h
  exact h

example : CollisionFree (checkedFixedInt q4_4) (-8) ∧ ¬ NeighborExact (FixedPoint.Number q4_4) (-8) := by
  rw [fixed_collisionFree, fixed_exactInt_iff, fixed_neighborExact_iff]
  decide +kernel

example (m : RoundingMode) : FixedPoint.Number.round? q4_4 m (8 : ℤ) = none := by
  rw [fixed_round?_eq_checked]
  decide +kernel

-- Equal failures do not collide, and a failed conversion is not collision-free.
example : ¬ CollisionFree (checkedFixedInt q4_4) 8 ∧ ¬ IntCollision (checkedFixedInt q4_4) 8 9 := by
  have h : checkedFixedInt q4_4 8 = none ∧ checkedFixedInt q4_4 9 = none := by decide +kernel
  simp [CollisionFree, IntCollision, observeInt, h.1, h.2]

-- Overflow to infinity is a successful special observation, distinct from failure.
example : observeInt (binaryInt .binary16 .nearestTiesToEven) 65536 = some Value.posInf := by
  have h : (Binary.ofRatWith .nearestTiesToEven 65536 : Result Binary16).value.datum = .inf false :=
    by decide +kernel
  simp [observeInt, binaryInt, h]

example (z : ℤ) : ¬ CollisionFree (fun _ => some (.nan : Value)) z := by
  simp [CollisionFree, observeInt, Value.finite]

-- Distinct cohort members have the same finite observation.
private def cohort (z : ℤ) : Option Decimal32 := some (if z = 0 then 1.00 else 1)

example : cohort 0 ≠ cohort 1 ∧ IntCollision cohort 0 1 := by
  have h : (1.00 : Decimal32).datum = (1 : Decimal32).datum := by decide +kernel
  have h' : (1 : Decimal32).datum = .fin false 1 := by decide +kernel
  refine ⟨by decide +kernel, by decide, 1, ?_, ?_⟩ <;> simp [observeInt, cohort, h, h', Std.signed]
