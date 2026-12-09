module

public import Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs
import all Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs
public import Silmaril.Numeric.Ieee754.SignedRationalRounding
import Mathlib.Tactic.NormNum

public section

namespace Silmaril.Proofs.Languages.Starlark.Binary64

open Silmaril.Languages.Starlark.Binary64
open Silmaril.Numeric.Ieee754.RationalRounding

theorem decimalMagnitude_eq (coefficient : Nat) (exponent : Int) :
    decimalMagnitude coefficient exponent = (coefficient : ℚ) * (10 : ℚ) ^ exponent := by
  simp [decimalMagnitude]

theorem decimalToFinite?_zero (exponent : Int) : decimalToFinite? 0 exponent = some 0 := by
  simp [decimalToFinite?]

theorem decimalToFinite?_some_iff {coefficient : Nat} (nonzero : coefficient ≠ 0)
    {exponent : Int} (bounded : exponent.natAbs ≤ 4096) (bits : UInt64) :
    decimalToFinite? coefficient exponent = some bits ↔
      decimalMagnitude coefficient exponent < overflowThreshold ∧
      bits = roundPositive (decimalMagnitude coefficient exponent) := by
  have nonnegative : 0 ≤ decimalMagnitude coefficient exponent := by
    unfold decimalMagnitude
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (by norm_num) exponent))
  rw [← not_le, ← roundPositive_overflow_iff _ nonnegative]
  by_cases infinite : roundPositive (decimalMagnitude coefficient exponent) = 0x7ff0000000000000 <;>
    simp [decimalToFinite?, nonzero, Nat.not_lt.mpr bounded, infinite, eq_comm]

end Silmaril.Proofs.Languages.Starlark.Binary64
