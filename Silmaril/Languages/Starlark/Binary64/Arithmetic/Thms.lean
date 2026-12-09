module

public import Silmaril.Languages.Starlark.Binary64.Arithmetic.DecimalLiteral.Thms
public import Silmaril.Numeric.Ieee754.Flags.DivSqrt
public import Silmaril.Numeric.Ieee754.SignedRationalRounding
import all Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs
import Silmaril.Proofs.Languages.Starlark.Binary64.Arithmetic

public section

namespace Silmaril.Languages.Starlark.Binary64

open Silmaril.Numeric.Ieee754 (F64)
open Silmaril.Numeric.Ieee754.FlagSpec (deliver)
open Silmaril.Numeric.Ieee754.F64 (rounded?)
open Silmaril.Numeric.Ieee754.RationalRounding

/-- Integer conversion fails exactly at the nearest-even overflow midpoint. -/
theorem intToFinite?_none_iff (value : Int) :
    intToFinite? value = none ↔ overflowThreshold ≤ (value.natAbs : Rat) :=
  Proofs.Languages.Starlark.Binary64.intToFinite?_none_iff value

theorem intToFinite?_some_iff (value : Int) (bits : UInt64) :
    intToFinite? value = some bits ↔ (value.natAbs : Rat) < overflowThreshold ∧
      bits = roundSigned (decide (value < 0)) (value.natAbs : Rat) :=
  Proofs.Languages.Starlark.Binary64.intToFinite?_some_iff value bits

theorem add_rounded {left right : UInt64} {a b : Rat}
    (lhs : (F64.ofBits left).toRat? = some a) (rhs : (F64.ofBits right).toRat? = some b) :
    rounded? (F64.ofBits (add left right)) = some (deliver .binary64 .nearestTiesToEven (a + b)) :=
  Silmaril.Numeric.Ieee754.F64.addWith_rounded? _ lhs rhs

theorem sub_rounded {left right : UInt64} {a b : Rat}
    (lhs : (F64.ofBits left).toRat? = some a) (rhs : (F64.ofBits right).toRat? = some b) :
    rounded? (F64.ofBits (sub left right)) = some (deliver .binary64 .nearestTiesToEven (a - b)) :=
  Silmaril.Numeric.Ieee754.F64.subWith_rounded? _ lhs rhs

theorem mul_rounded {left right : UInt64} {a b : Rat}
    (lhs : (F64.ofBits left).toRat? = some a) (rhs : (F64.ofBits right).toRat? = some b) :
    rounded? (F64.ofBits (mul left right)) = some (deliver .binary64 .nearestTiesToEven (a * b)) :=
  Silmaril.Numeric.Ieee754.F64.mulWith_rounded? _ lhs rhs

theorem div_rounded {left right : UInt64} {a b : Rat}
    (lhs : (F64.ofBits left).toRat? = some a) (rhs : (F64.ofBits right).toRat? = some b) (nonzero : b ≠ 0) :
    rounded? (F64.ofBits (div left right)) = some (deliver .binary64 .nearestTiesToEven (a / b)) :=
  Silmaril.Numeric.Ieee754.F64.divWith_rounded? _ lhs rhs nonzero

/-- Floor division rounds the exact quotient to binary64 before taking the floor. -/
theorem floorDiv_of_finite_quotient {left right : UInt64} {quotient : Rat}
    (reached : (F64.ofBits (div left right)).toRat? = some quotient) :
    rounded? (F64.ofBits (floorDiv left right)) = some (.finite (quotient.floor : Rat)) :=
  Silmaril.Numeric.Ieee754.F64.roundIntegral_rounded? .towardNegative reached

/-- Align two nonzero finite operands on their common dyadic grid. The
truncating remainder uses an exact integer modulus and the dividend's sign,
even when the modulus is zero. -/
theorem fmod_of_finite {left right : F64} {sx sy : Float.Model.UnpackedFloat.Sign}
    {mx my : Nat} {ex ey : Int} {px : 0 < mx} {py : 0 < my}
    (lhs : left.model.unpack = .finite sx mx ex px)
    (rhs : right.model.unpack = .finite sy my ey py) :
    let exponent := min ex ey
    let magnitude : Int := ((mx * 2 ^ (ex - exponent).toNat) % (my * 2 ^ (ey - exponent).toNat) : Nat)
    F64.fmod left right = F64.ofModel (Float.Model.pack
      (Float.Model.UnpackedFloat.normalize .binary64
        (if sx == .negative then -magnitude else magnitude) exponent sx)) :=
  Proofs.Languages.Starlark.Binary64.fmod_of_finite lhs rhs

theorem mod_unadjusted_of_zero (left right : UInt64)
    (zero : (F64.fmod (F64.ofBits left) (F64.ofBits right)).isZero = true) :
    mod left right = (F64.fmod (F64.ofBits left) (F64.ofBits right)).bits :=
  Proofs.Languages.Starlark.Binary64.mod_unadjusted_of_zero left right zero

theorem mod_adjusted (left right : UInt64)
    (opposite : (F64.ofBits left).lessThan F64.zero ≠ (F64.ofBits right).lessThan F64.zero)
    (nonzero : (F64.fmod (F64.ofBits left) (F64.ofBits right)).isZero = false) :
    mod left right = add (F64.fmod (F64.ofBits left) (F64.ofBits right)).bits right :=
  Proofs.Languages.Starlark.Binary64.mod_adjusted left right opposite nonzero

end Silmaril.Languages.Starlark.Binary64
