module

public import Silmaril.Numeric.Approx.Integer.Formats.Defs
public import Silmaril.Numeric.Approx.Integer.Thms
public import Silmaril.Numeric.Approx.Formats.Thms
public import Silmaril.Numeric.Ieee754.Integers.Binary.Thms
import Silmaril.Proofs.Numeric.Approx.Integer.Formats.Boundaries
import Silmaril.Proofs.Numeric.Approx.Integer.Formats.Fixed

/-! Integer images and conversion uniqueness for lawful formats. -/

public section

namespace Silmaril.Numeric.Approx

open Formats Ieee754 Ieee754.Std

section Grid

variable {α : Type*} [GeneralView α] [HasFormat α] [LawfulFormat α] {f : Floating}

theorem exactInt_iff_contains (z : ℤ) : ExactInt α z ↔ (format α).Contains z :=
  Proofs.Numeric.Approx.Integer.exactInt_iff_contains z

/-- Lawful carriers of the same grid have the same integer image. Their
encodings and conversion policies need not agree. -/
theorem exactInt_iff_of_format_eq {β : Type*} [GeneralView β] [HasFormat β] [LawfulFormat β]
    (h : format α = format β) (z : ℤ) : ExactInt α z ↔ ExactInt β z := by
  rw [exactInt_iff_contains, exactInt_iff_contains, h]

/-- If exponent zero fits, integer magnitudes need only nonnegative exponents.
The upper exponent bound still applies, even far beyond the contiguous range. -/
theorem floating_exactInt_iff (hf : format α = .floating f)
    (hl : f.qmin ≤ 0) (hu : 0 ≤ f.qmax) (z : ℤ) :
    ExactInt α z ↔ ∃ k e : ℕ, k < f.limit ∧ (e : ℤ) ≤ f.qmax ∧
      z.natAbs = k * f.radix ^ e :=
  Proofs.Numeric.Approx.Integer.floating_exactInt_iff hf hl hu z

/-- Exponent one lets the format carry into the first spaced decade or binade. -/
theorem floating_exactIntRange (hf : format α = .floating f)
    (hl : f.qmin ≤ 0) (hu : 1 ≤ f.qmax) : ExactIntRange α f.limit f.limit :=
  Proofs.Numeric.Approx.Integer.floating_exactIntRange hf hl hu

theorem floating_neighborExact_iff (hf : format α = .floating f)
    (hl : f.qmin ≤ 0) (hu : 1 ≤ f.qmax) (z : ℤ) :
    NeighborExact α z ↔ z.natAbs < f.limit :=
  Proofs.Numeric.Approx.Integer.floating_neighborExact_iff hf hl hu z

end Grid

section Binary

variable (F : Interchange)

theorem binary_exactInt_iff (z : ℤ) : ExactInt (Binary F) z ↔ F.fmt.IntegerExact z :=
  Proofs.Numeric.Approx.Integer.binary_exactInt_iff F z

theorem binary_neighborExact_iff (z : ℤ) : NeighborExact (Binary F) z ↔ F.fmt.IntegerSafe z := by
  simp only [NeighborExact, BinFormat.IntegerSafe, binary_exactInt_iff]

theorem binary_exactIntRange (he : F.fmt.prec ≤ F.fmt.emax) :
    ExactIntRange (Binary F) (2 ^ F.fmt.prec : ℕ) (2 ^ F.fmt.prec : ℕ) :=
  Proofs.Numeric.Approx.Integer.binary_exactIntRange F he

theorem binary_roundTrips (m : RoundingMode) (z : ℤ) :
    RoundTrips (binaryInt F m) z ↔ ExactInt (Binary F) z :=
  Proofs.Numeric.Approx.Integer.binary_roundTrips F m z

/-- Uniqueness of the finite observation against every integer, in each mode. -/
theorem binary_collisionFree (he : F.fmt.prec ≤ F.fmt.emax)
    (m : RoundingMode) {z : ℤ} (hz : NeighborExact (Binary F) z) :
    CollisionFree (binaryInt F m) z :=
  Proofs.Numeric.Approx.Integer.binary_collisionFree F he m
    ((F.fmt.integerSafe_iff he z).mp ((binary_neighborExact_iff F z).mp hz))

theorem binary_boundary (he : F.fmt.prec ≤ F.fmt.emax) :
    let c := binaryInt F .nearestTiesToEven
    let n : ℤ := (2 ^ F.fmt.prec : ℕ)
    IntCollision c n (n + 1) ∧ IntCollision c (-n) (-(n + 1)) :=
  Proofs.Numeric.Approx.Integer.binary_boundary F he

/-- The finite-observation and packed-word criteria give the same maximal
centered radius for nearest-even. This is an interval theorem. -/
theorem binary_unique_radius (he : F.fmt.prec ≤ F.fmt.emax) (r : ℕ) :
    (∀ a : ℤ, a.natAbs ≤ r → CollisionFree (binaryInt F .nearestTiesToEven) a) ↔
      r < 2 ^ F.fmt.prec :=
  Proofs.Numeric.Approx.Integer.binary_unique_radius F he r

end Binary

section Carriers

theorem f32_exactInt_iff (z : ℤ) : ExactInt F32 z ↔ BinFormat.binary32.IntegerExact z :=
  (exactInt_iff_of_format_eq (α := F32) (β := Binary32) rfl z).trans
    (binary_exactInt_iff .binary32 z)

theorem f64_exactInt_iff (z : ℤ) : ExactInt F64 z ↔ BinFormat.binary64.IntegerExact z :=
  (exactInt_iff_of_format_eq (α := F64) (β := Binary64) rfl z).trans
    (binary_exactInt_iff .binary64 z)

/-- The auxiliary interchange grid has precision 64 and emax 16383.
Only the finite image transfers. x87 stores the leading bit explicitly. -/
theorem supported80_exactInt_iff (z : ℤ) :
    ExactInt Supported80 z ↔ BinFormat.x87Extended.IntegerExact z := by
  let F : Interchange := { w := 15, t := 63 }
  exact (exactInt_iff_of_format_eq (α := Supported80) (β := Binary F) rfl z).trans
    (binary_exactInt_iff F z)

theorem f32_exactIntRange : ExactIntRange F32 (2 ^ 24 : ℕ) (2 ^ 24 : ℕ) :=
  floating_exactIntRange (f := .binary .binary32) rfl (by decide) (by decide)

theorem f64_exactIntRange : ExactIntRange F64 (2 ^ 53 : ℕ) (2 ^ 53 : ℕ) :=
  floating_exactIntRange (f := .binary .binary64) rfl (by decide) (by decide)

theorem supported80_exactIntRange : ExactIntRange Supported80 (2 ^ 64 : ℕ) (2 ^ 64 : ℕ) :=
  floating_exactIntRange (f := .binary .x87Extended) rfl (by decide) (by decide)

theorem f32_neighborExact_iff (z : ℤ) : NeighborExact F32 z ↔ z.natAbs < 2 ^ 24 :=
  floating_neighborExact_iff (f := .binary .binary32) rfl (by decide) (by decide) z

theorem f64_neighborExact_iff (z : ℤ) : NeighborExact F64 z ↔ z.natAbs < 2 ^ 53 :=
  floating_neighborExact_iff (f := .binary .binary64) rfl (by decide) (by decide) z

theorem supported80_neighborExact_iff (z : ℤ) : NeighborExact Supported80 z ↔ z.natAbs < 2 ^ 64 :=
  floating_neighborExact_iff (f := .binary .x87Extended) rfl (by decide) (by decide) z

end Carriers

section Decimal

variable (F : DecimalFormat)

theorem decimal_exactInt_iff (z : ℤ) :
    ExactInt (Decimal F) z ↔ ∃ k e : ℕ, k < F.limit ∧ (e : ℤ) ≤ F.qmax ∧
      z.natAbs = k * 10 ^ e := by
  have h := floating_exactInt_iff (α := Decimal F) (f := .decimal F) rfl
    (by cases F <;> decide) (by cases F <;> decide) z
  cases F <;> exact h

theorem decimal_exactIntRange : ExactIntRange (Decimal F) F.limit F.limit :=
  floating_exactIntRange (f := .decimal F) rfl (by cases F <;> decide) (by cases F <;> decide)

theorem decimal_neighborExact_iff (z : ℤ) : NeighborExact (Decimal F) z ↔ z.natAbs < F.limit :=
  floating_neighborExact_iff (f := .decimal F) rfl (by cases F <;> decide) (by cases F <;> decide) z

theorem decimal_roundTrips (m : RoundingMode) (z : ℤ) :
    RoundTrips (decimalInt F m) z ↔ ExactInt (Decimal F) z :=
  Proofs.Numeric.Approx.Integer.decimal_roundTrips F m z

theorem decimal_collisionFree (m : RoundingMode) {z : ℤ} (hz : NeighborExact (Decimal F) z) :
    CollisionFree (decimalInt F m) z :=
  Proofs.Numeric.Approx.Integer.decimal_collisionFree F m ((decimal_neighborExact_iff F z).mp hz)

theorem decimal_boundary :
    let c := decimalInt F .nearestTiesToEven
    let n : ℤ := F.limit
    IntCollision c n (n + 1) ∧ IntCollision c (-n) (-(n + 1)) :=
  Proofs.Numeric.Approx.Integer.decimal_boundary F

theorem decimal_unique_radius (r : ℕ) :
    (∀ a : ℤ, a.natAbs ≤ r → CollisionFree (decimalInt F .nearestTiesToEven) a) ↔ r < F.limit :=
  Proofs.Numeric.Approx.Integer.decimal_unique_radius F r

theorem decimal_checked (z : ℤ) : checkedDecimalInt F z ≠ none ↔ ExactInt (Decimal F) z :=
  Proofs.Numeric.Approx.Integer.decimal_checked F z

theorem decimal_checked_roundTrips {z : ℤ} (h : checkedDecimalInt F z ≠ none) :
    RoundTrips (checkedDecimalInt F) z :=
  Proofs.Numeric.Approx.Integer.decimal_checked_roundTrips F h

theorem decimal_checked_collisionFree (z : ℤ) :
    CollisionFree (checkedDecimalInt F) z ↔ ExactInt (Decimal F) z :=
  (checked_collisionFree (fun _ => decimal_checked_roundTrips F) z).trans (decimal_checked F z)

end Decimal

section Fixed

variable (F : FixedPoint.Format)

theorem fixed_exactInt_iff (z : ℤ) :
    ExactInt (FixedPoint.Number F) z ↔ -(fixedLower F : ℤ) ≤ z ∧ z ≤ fixedUpper F :=
  Proofs.Numeric.Approx.Integer.fixed_exactInt_iff F z

theorem fixed_exactIntRange : ExactIntRange (FixedPoint.Number F) (fixedLower F) (fixedUpper F) :=
  Proofs.Numeric.Approx.Integer.fixed_exactIntRange F

theorem fixed_neighborExact_iff (z : ℤ) :
    NeighborExact (FixedPoint.Number F) z ↔ -(fixedLower F : ℤ) < z ∧ z < fixedUpper F := by
  simp only [NeighborExact, fixed_exactInt_iff]
  omega

/-- Integer inputs are on the unbounded Q grid in every mode. Only the storage check can fail. -/
theorem fixed_round?_eq_checked (m : RoundingMode) (z : ℤ) :
    FixedPoint.Number.round? F m z = checkedFixedInt F z :=
  Proofs.Numeric.Approx.Integer.fixed_round?_eq_checked F m z

theorem fixed_checked (z : ℤ) : checkedFixedInt F z ≠ none ↔ ExactInt (FixedPoint.Number F) z :=
  Proofs.Numeric.Approx.Integer.fixed_checked F z

theorem fixed_roundTrips {z : ℤ} (h : checkedFixedInt F z ≠ none) :
    RoundTrips (checkedFixedInt F) z :=
  Proofs.Numeric.Approx.Integer.fixed_roundTrips F h

theorem fixed_collisionFree (z : ℤ) :
    CollisionFree (checkedFixedInt F) z ↔ ExactInt (FixedPoint.Number F) z :=
  (checked_collisionFree (fun _ => fixed_roundTrips F) z).trans (fixed_checked F z)

end Fixed
end Silmaril.Numeric.Approx
