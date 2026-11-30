module

public import Silmaril.Languages.MLIR.TensorAdd.Defs
import Mathlib.Tactic.Ring
import Silmaril.SSA.MLIR.Tensor.Thms

public section

namespace Silmaril.Proofs.MLIR.TensorAdd

open Silmaril.MLIR
open Silmaril.MLIR.Tensor Silmaril.MLIR.TensorAdd Numeric
open Numeric.Ieee754.Rounding (unitRoundoff halfMinSubnormal)

theorem signedAdd_exact {shape : Shape} {width : Arith.Width}
    (left right : Tensor shape (BitVec width.val)) (i : Index shape)
    (hfit : ¬ (left i).saddOverflow (right i)) :
    (extract (binary (width := width) .addi left right) i).toInt =
      (left i).toInt + (right i).toInt := by
  rw [extract_binary]
  exact BitVec.toInt_add_of_not_saddOverflow hfit

theorem roundedAdd_within {shape : Shape} (format : ArithmeticFormat)
    {left right : Tensor shape (Arithmetic.Value format)}
    {x y leftError rightError : Tensor shape ℝ}
    (hl : Within Scalar.toRat? left x leftError)
    (hr : Within Scalar.toRat? right y rightError)
    (hfit : ∀ i, Arithmetic.AddNoOverflow format (left i) (right i)) :
    Within Scalar.toRat? (roundedAdd format left right) (fun i => x i + y i)
      (fun i => addBudget format (x i) (y i) (leftError i) (rightError i)) := by
  intro i
  obtain ⟨a, ha, ea⟩ := hl i
  obtain ⟨b, hb, eb⟩ := hr i
  obtain ⟨r, hval, hround⟩ := Arithmetic.add_error format (left i) (right i) a b ha hb (hfit i)
  let decodedSum : ℝ := (a : ℝ) + (b : ℝ)
  let exactSum := x i + y i
  let inputError := leftError i + rightError i
  have hinput : |decodedSum - exactSum| ≤ inputError := by
    calc
      _ = |((a : ℝ) - x i) + ((b : ℝ) - y i)| := by
        congr 1
        dsimp [decodedSum, exactSum]
        ring
      _ ≤ |(a : ℝ) - x i| + |(b : ℝ) - y i| := abs_add_le _ _
      _ ≤ inputError := add_le_add ea eb
  have hmag : |decodedSum| ≤ |exactSum| + inputError := by
    have h := (abs_sub_abs_le_abs_sub decodedSum exactSum).trans hinput
    linarith
  have hu : 0 ≤ unitRoundoff format.core := by
    unfold unitRoundoff
    exact le_of_lt (zpow_pos (by norm_num) _)
  have hscaled := mul_le_mul_of_nonneg_left hmag hu
  refine ⟨r, hval, ?_⟩
  calc
    |(r : ℝ) - exactSum| ≤ |(r : ℝ) - decodedSum| + |decodedSum - exactSum| := abs_sub_le _ _ _
    _ ≤ (unitRoundoff format.core * |decodedSum| + halfMinSubnormal format.core) + inputError :=
      add_le_add hround hinput
    _ ≤ (unitRoundoff format.core * (|exactSum| + inputError) + halfMinSubnormal format.core) +
        inputError := add_le_add (add_le_add hscaled le_rfl) le_rfl
    _ = _ := add_comm _ _

end Silmaril.Proofs.MLIR.TensorAdd
