module

public import Silmaril.Numeric.Ieee754.Rounding.ScalarError
public import Silmaril.SSA.MLIR.Tensor.Defs

/-! # Pointwise numeric addition on static tensor indices

Flag-free `arith.addi` keeps its wrapping semantics when the signed fit guard fails.
The rounded tensor operation models pointwise addition and supplies no floating-point
execution, layout lowering, or proof of a particular adapter's observation law.
-/

@[expose] public section

namespace Silmaril.MLIR.TensorAdd

open Tensor
open Numeric
open Numeric.Ieee754.Rounding (unitRoundoff halfMinSubnormal)

universe u

/-- Every logical element has a finite rational observation within its absolute error
budget. A decoder returning `none` at an index cannot witness the relation there.
For the floating-point decoder, NaNs and infinities have no rational observation,
and both signed zeros have the same observation. -/
def Within {shape : Shape} {α : Type u} (decode : α → Option ℚ)
    (actual : Tensor shape α) (exact budget : Tensor shape ℝ) : Prop :=
  ∀ i, ∃ q : ℚ, decode (actual i) = some q ∧ |(q : ℝ) - exact i| ≤ budget i

/-- Pointwise use of the Numeric scalar adder with nearest-even rounding and
gradual underflow on input and output. The shape fixes the logical indices. -/
def roundedAdd {shape : Shape} (format : ArithmeticFormat)
    (left right : Tensor shape (Arithmetic.Value format)) :
    Tensor shape (Arithmetic.Value format) :=
  fun i => Arithmetic.add format (left i) (right i) {}

/-- Output error budget from the two input budgets and the exact sum.
The sum of the input budgets also bounds how much larger the magnitude of
the decoded sum can be than the magnitude of the exact sum. -/
noncomputable def addBudget (format : ArithmeticFormat) (x y leftError rightError : ℝ) : ℝ :=
  let inputError := leftError + rightError
  inputError + (unitRoundoff format.core * (|x + y| + inputError) + halfMinSubnormal format.core)

end Silmaril.MLIR.TensorAdd
