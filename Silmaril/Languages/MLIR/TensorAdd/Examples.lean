module

import Silmaril.Languages.MLIR.TensorAdd.Thms

namespace Silmaril.MLIR.TensorAdd

open Tensor Numeric

private def i8 : Arith.Width := ⟨8, by decide⟩

-- At the top of the signed range, the existing flag-free operation wraps.
example :
    (127 : BitVec 8).saddOverflow 1 = true ∧
      (extract (binary (width := i8) .addi (shape := []) (splat 127) (splat 1)) ()).toInt = -128 := by
  decide

private def one : Tensor [2] (Arithmetic.Value .f32) := splat (Scalar.ofBits 0x3f800000)
private def halfUlp : Tensor [2] (Arithmetic.Value .f32) := splat (Scalar.ofBits 0x33800000)

-- Each element is an exact halfway case at 1 and rounds to even, at 1.
example : ((roundedAdd .f32 one halfUlp (⟨1, by decide⟩, ())).toRat?) = some 1 := by
  decide +kernel

-- The first addition's finite result and budget discharge the second input obligation.
example {shape : Shape} (format : ArithmeticFormat)
    {a b c : Tensor shape (Arithmetic.Value format)}
    {x y z ea eb ec : Tensor shape ℝ}
    (ha : Within Scalar.toRat? a x ea) (hb : Within Scalar.toRat? b y eb)
    (hc : Within Scalar.toRat? c z ec)
    (hab : ∀ i, Arithmetic.AddNoOverflow format (a i) (b i))
    (habc : ∀ i, Arithmetic.AddNoOverflow format (roundedAdd format a b i) (c i)) :
    Within Scalar.toRat? (roundedAdd format (roundedAdd format a b) c)
      (fun i => (x i + y i) + z i)
      (fun i => addBudget format (x i + y i) (z i) (addBudget format (x i) (y i) (ea i) (eb i))
        (ec i)) :=
  roundedAdd_within format (roundedAdd_within format ha hb hab) hc habc

end Silmaril.MLIR.TensorAdd
