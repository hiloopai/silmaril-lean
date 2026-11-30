module

public import Silmaril.Languages.MLIR.TensorAdd.Defs
import Silmaril.Proofs.Languages.MLIR.TensorAdd.Addition

public section

namespace Silmaril.MLIR.TensorAdd

open Tensor Numeric

/-- Under the signed no-overflow guard at the selected index, the existing modular
`arith.addi` tensor operation agrees with mathematical integer addition.
For width `w`, the guard requires the sum to lie in `[-2^(w-1), 2^(w-1))`. -/
theorem signedAdd_exact {shape : Shape} {width : Arith.Width}
    (left right : Tensor shape (BitVec width.val)) (i : Index shape)
    (hfit : ¬ (left i).saddOverflow (right i)) :
    (extract (binary (width := width) .addi left right) i).toInt =
      (left i).toInt + (right i).toInt :=
  Proofs.MLIR.TensorAdd.signedAdd_exact left right i hfit

/-- The input relations supply finite operands and their budgets. The guard
checks that the rounded sum fits at every index. The result again has a
finite observation and an error budget, so it can serve as a later input. -/
theorem roundedAdd_within {shape : Shape} (format : ArithmeticFormat)
    {left right : Tensor shape (Arithmetic.Value format)}
    {x y leftError rightError : Tensor shape ℝ}
    (hl : Within Scalar.toRat? left x leftError)
    (hr : Within Scalar.toRat? right y rightError)
    (hfit : ∀ i, Arithmetic.AddNoOverflow format (left i) (right i)) :
    Within Scalar.toRat? (roundedAdd format left right) (fun i => x i + y i)
      (fun i => addBudget format (x i) (y i) (leftError i) (rightError i)) :=
  Proofs.MLIR.TensorAdd.roundedAdd_within format hl hr hfit

/-- An execution adapter must supply the rounded result at every logical index.
The observation can be partial, but `hresult` rules out a missing result on the
indices of this shape. This statement consumes the adapter's observation law. -/
theorem observedAdd_within {shape : Shape} (format : ArithmeticFormat)
    {left right : Tensor shape (Arithmetic.Value format)}
    {result : Tensor shape (Option (Arithmetic.Value format))}
    {x y leftError rightError : Tensor shape ℝ}
    (hl : Within Scalar.toRat? left x leftError)
    (hr : Within Scalar.toRat? right y rightError)
    (hfit : ∀ i, Arithmetic.AddNoOverflow format (left i) (right i))
    (hresult : ∀ i, result i = some (roundedAdd format left right i)) :
    Within (fun value => value.bind Scalar.toRat?) result (fun i => x i + y i)
      (fun i => addBudget format (x i) (y i) (leftError i) (rightError i)) := by
  intro i
  simpa only [hresult i, Option.bind_some] using roundedAdd_within format hl hr hfit i

end Silmaril.MLIR.TensorAdd
