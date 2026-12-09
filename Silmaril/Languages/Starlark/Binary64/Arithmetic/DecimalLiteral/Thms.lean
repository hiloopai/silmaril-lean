module

public import Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs
public import Silmaril.Numeric.Ieee754.SignedRationalRounding
import Silmaril.Proofs.Languages.Starlark.Binary64.Arithmetic.DecimalLiteral

public section

namespace Silmaril.Languages.Starlark.Binary64

open Silmaril.Numeric.Ieee754.RationalRounding

theorem decimalMagnitude_eq (coefficient : Nat) (exponent : Int) :
    decimalMagnitude coefficient exponent = (coefficient : ℚ) * (10 : ℚ) ^ exponent :=
  Proofs.Languages.Starlark.Binary64.decimalMagnitude_eq coefficient exponent

theorem decimalToFinite?_zero (exponent : Int) : decimalToFinite? 0 exponent = some 0 :=
  Proofs.Languages.Starlark.Binary64.decimalToFinite?_zero exponent

theorem decimalToFinite?_some_iff {coefficient : Nat} (nonzero : coefficient ≠ 0)
    {exponent : Int} (bounded : exponent.natAbs ≤ 4096) (bits : UInt64) :
    decimalToFinite? coefficient exponent = some bits ↔
      decimalMagnitude coefficient exponent < overflowThreshold ∧
      bits = roundPositive (decimalMagnitude coefficient exponent) :=
  Proofs.Languages.Starlark.Binary64.decimalToFinite?_some_iff nonzero bounded bits

end Silmaril.Languages.Starlark.Binary64
