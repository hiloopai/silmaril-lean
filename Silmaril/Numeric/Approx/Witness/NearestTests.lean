module

import Silmaril.Numeric.Approx.Witness.NearestThms
meta import Silmaril.Numeric.Approx.Witness.Nearest

/-! Range guards, gradual underflow, and the product used for the second budget. -/

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.ErasedWitness
open Silmaril.Numeric.Ieee754

private def pair {A : Type} (v : A) (q : ℚ) : ErasedWitness A ℝ := ⟨v, .mk q⟩

private theorem exact_pair {A : Type} [GeneralView A] [GeneralExactView A ℚ] (v : A) (q : ℚ)
    (h : toGeneralExact (κ := ℚ) v = .num (Extended.finite q)) :
    Witness.Finite (pair v q) q (pair v q).actual.out 0 := by
  refine ⟨?_, rfl, by simp [pair]⟩
  rw [toValue_eq, ← GeneralExactView.coherent (κ := ℚ), show (pair v q).approx = v from rfl, h]
  rfl

-- The least binary16 subnormal times one half rounds to zero. Adding one
-- is exact, but must keep the product's underflow and inexact flags.
private def one := pair (1 : Binary16) 1
private def tiny := pair (⟨1#_⟩ : Binary16) (1 / 2^24)
private def half := pair (0.5 : Binary16) (1 / 2)

example : (binaryAddMul one tiny half).map approx =
    ⟨1, { underflow := true, inexact := true }⟩ := by decide +kernel
#guard (binaryAddMul one tiny half).flags.underflow

example : Witness.error (binaryAddMul one tiny half).value ≤
    ENNReal.ofReal (addMulBudget .binary16 1 (1 / 2^24) (1 / 2) half.actual.out 0 0 0) := by
  apply error_binary_add_mul_rne
  all_goals first | exact exact_pair _ _ (by decide +kernel) | decide +kernel

-- The rational budget cannot distinguish zero signs. The lifted operations still do.
private def negZero := pair (⟨0x8000#_⟩ : Binary16) 0
example : (binaryAddMul negZero negZero one).map approx = ⟨negZero.approx, {}⟩ :=
  by decide +kernel

-- The pre-addition magnitude vanishes after separate rounding, even
-- though the exact fused expression is nonzero.
example : -1 + rounded .binary32 ((1 + 1 / 2^23) * (1 - 1 / 2^23)) = 0 := by decide +kernel
example : Precision.errorBound .binary32 0 = 2 ^ (-150 : ℤ) := by decide +kernel

-- A finite fused result cannot rescue an overflowing intermediate.
example : |(-65504 : ℚ) + 65504 * 2| ≤ Std.BinFormat.binary16.maxFinite ∧
    ¬ |(65504 : ℚ) * 2| ≤ Std.BinFormat.binary16.maxFinite := by decide +kernel

private def extOne : X87Real :=
  pair (⟨⟨0x3fff, 0x8000000000000000⟩, by decide +kernel⟩ : Formats.Supported80) 1

example : ∃ p r, x87? .mul 3 0 extOne extOne = some p ∧
    x87? .add 3 0 extOne p.value = some r ∧
    Witness.error r.value ≤ ENNReal.ofReal (addMulBudget .x87Extended 1 1 1 extOne.actual.out 0 0 0) := by
  have h : Witness.Finite extOne (1 : ℚ) extOne.actual.out 0 := exact_pair _ _ (by decide +kernel)
  exact error_x87_add_mul_rne (pc := 3) (f := .x87Extended) rfl h h h (by decide +kernel) (by decide +kernel)

-- In single precision the exact sum is a midpoint even in 80-bit storage.
private def extTiny : X87Real :=
  pair (⟨⟨0x3fe7, 0x8000000000000000⟩, by decide +kernel⟩ : Formats.Supported80) (1 / 2^24)

example : ∃ p r, x87? .mul 0 0 extOne extTiny = some p ∧
    x87? .add 0 0 extOne p.value = some r ∧
    Witness.error r.value ≤
      ENNReal.ofReal (addMulBudget .x87PrecisionSingle 1 1 (1 / 2^24) extTiny.actual.out 0 0 0) := by
  apply error_x87_add_mul_rne (pc := 0) (f := .x87PrecisionSingle) rfl
  all_goals first | exact exact_pair _ _ (by decide +kernel) | decide +kernel

example : (Witness.X87.encoding? 2).map Std.Encoding.fmt = some .x87PrecisionDouble := rfl
example : (Witness.X87.encoding? 1).map Std.Encoding.fmt = none := rfl
