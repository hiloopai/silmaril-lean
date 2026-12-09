module

public import Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs
import all Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs
public import Silmaril.Numeric.Ieee754.SignedRationalRounding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

namespace Silmaril.Proofs.Languages.Starlark.Binary64

open Silmaril.Languages.Starlark.Binary64
open Silmaril.Numeric.Ieee754 (F64)
open Silmaril.Numeric.Ieee754.RationalRounding

theorem intToFinite?_none_iff (value : Int) :
    intToFinite? value = none ↔ overflowThreshold ≤ (value.natAbs : Rat) := by
  have nonnegative : 0 ≤ (value.natAbs : Rat) := by positivity
  rw [← roundPositive_overflow_iff _ nonnegative]
  simp [intToFinite?]

theorem intToFinite?_some_iff (value : Int) (bits : UInt64) :
    intToFinite? value = some bits ↔ (value.natAbs : Rat) < overflowThreshold ∧
      bits = roundSigned (decide (value < 0)) (value.natAbs : Rat) := by
  have nonnegative : 0 ≤ (value.natAbs : Rat) := by positivity
  rw [← not_le, ← roundPositive_overflow_iff _ nonnegative]
  simp [intToFinite?, roundSigned, eq_comm]

theorem fmod_of_finite {left right : F64} {sx sy : Float.Model.UnpackedFloat.Sign}
    {mx my : Nat} {ex ey : Int} {px : 0 < mx} {py : 0 < my}
    (lhs : left.model.unpack = .finite sx mx ex px)
    (rhs : right.model.unpack = .finite sy my ey py) :
    let exponent := min ex ey
    let magnitude : Int := ((mx * 2 ^ (ex - exponent).toNat) % (my * 2 ^ (ey - exponent).toNat) : Nat)
    F64.fmod left right = F64.ofModel (Float.Model.pack
      (Float.Model.UnpackedFloat.normalize .binary64
        (if sx == .negative then -magnitude else magnitude) exponent sx)) := by
  dsimp only
  rw [F64.fmod, lhs, rhs]
  let nx := mx * 2 ^ (ex - min ex ey).toNat
  let ny := my * 2 ^ (ey - min ex ey).toNat
  let result := fun (r : Int) => F64.ofModel (Float.Model.pack
    (Float.Model.UnpackedFloat.normalize .binary64
      (if sx == .negative then -r else r) (min ex ey) sx))
  change result ((nx : Int) - (nx / ny : Nat) * (ny : Int)) = result (nx % ny : Nat)
  have modulus : ((nx % ny : Nat) : Int) = (nx : Int) - (nx / ny : Nat) * (ny : Int) := calc
    _ = ((nx - ny * (nx / ny) : Nat) : Int) := congrArg Int.ofNat (Nat.mod_def nx ny)
    _ = _ := by rw [Int.natCast_sub (Nat.mul_div_le nx ny), Int.natCast_mul ny (nx / ny), mul_comm (ny : Int)]
  exact congrArg result modulus.symm

theorem mod_unadjusted_of_zero (left right : UInt64)
    (zero : (F64.fmod (F64.ofBits left) (F64.ofBits right)).isZero = true) :
    mod left right = (F64.fmod (F64.ofBits left) (F64.ofBits right)).bits := by
  simp [mod, zero]

theorem mod_adjusted (left right : UInt64)
    (opposite : (F64.ofBits left).lessThan F64.zero ≠ (F64.ofBits right).lessThan F64.zero)
    (nonzero : (F64.fmod (F64.ofBits left) (F64.ofBits right)).isZero = false) :
    mod left right = add (F64.fmod (F64.ofBits left) (F64.ofBits right)).bits right := by
  simp [mod, nonzero, bne_iff_ne, opposite]

end Silmaril.Proofs.Languages.Starlark.Binary64
