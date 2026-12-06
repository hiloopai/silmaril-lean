module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs

@[expose] public section

/-! # The explicit shape of a decompiled float constant

`floatWax t b` states, without calling the production literal printer `Convert.floatLit`, the
Wax expression the decompiler writes for the float constant with bit pattern `b`. With exponent
and mantissa widths `(8, 23)` at `f32` and `(11, 52)` at `f64`:

* the magnitude is the float literal `floatMag e m b`, the spelling of the bits without the sign
  (`inf`, `nan:0x…`, zero, subnormal or normal hex float);
* it is under a unary minus (`signed`) exactly when the sign bit `floatNeg e m b` is set;
* at `f32` it has the ascription `(… : f32)` (`ascribed`). At `f64` there is no ascription.

`floatNeg`, `floatMag`, `signed` and `ascribed` are the existing numeric-profile helpers
(`Num.Defs`). `Reify.Thms` proves `Convert.floatLit t b = floatWax t b` and that a float constant
is a reified operand in any context. This covers only the decompiler's reconstruction of the
constant; reading the spelling back (float text readback) is not covered.

`fbinWax o a b` is the expected expression of a float binary operator: infix `+ - * /`, or the
methods `min`, `max` and `copysign`. `fcmpWax o a b` is a float comparison, an infix operator
with an `i32` result. `Reify.Thms` proves both reified (`reifies_fbin`, `reifies_fcmp`).

`funopWax o a` is a float unary operator: `-a` for `neg`, and the method call `a.name()` for
`abs`, `sqrt`, `ceil`, `floor`, `trunc` and `nearest` (`funopName`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The expected Wax expression of the float constant `b` of type `t`. -/
def floatWax : (t : Silmaril.Wasm.FloatType) → BitVec t.width → Instr Loc
  | .f32, b => ascribed .f32 (signed (floatNeg 8 23 b.toNat) (.float (floatMag 8 23 b.toNat)))
  | .f64, b => signed (floatNeg 11 52 b.toNat) (.float (floatMag 11 52 b.toNat))

/-- The expected Wax expression of the float binary operator `o` on `a` and `b`: infix `+`, `-`,
`*` and `/`, and the methods `a.min(b)`, `a.max(b)` and `a.copysign(b)`. -/
def fbinWax (o : Silmaril.Wasm.FloatBinOp) (a b : Instr Loc) : Instr Loc :=
  match o with
  | .add => Convert.mk (.binOp (Convert.L .add) a b)
  | .sub => Convert.mk (.binOp (Convert.L .sub) a b)
  | .mul => Convert.mk (.binOp (Convert.L .mul) a b)
  | .div => Convert.mk (.binOp (Convert.L (.div none)) a b)
  | .min => Convert.method "min" a [b]
  | .max => Convert.method "max" a [b]
  | .copysign => Convert.method "copysign" a [b]

/-- The Wax operator of a float comparison: `==`, `!=`, and the unsigned-free `<`, `>`, `<=`,
`>=`. -/
def fcmpOp : Silmaril.Wasm.FloatRelOp → BinOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt none
  | .gt => .gt none
  | .le => .le none
  | .ge => .ge none

/-- The expected Wax expression of the float comparison `o` on `a` and `b`, an infix operator
with an `i32` result. -/
def fcmpWax (o : Silmaril.Wasm.FloatRelOp) (a b : Instr Loc) : Instr Loc :=
  Convert.mk (.binOp (Convert.L (fcmpOp o)) a b)

/-- The method name of a float unary operator other than `neg`. -/
def funopName : Silmaril.Wasm.FloatUnOp → String
  | .abs => "abs" | .sqrt => "sqrt" | .ceil => "ceil" | .floor => "floor"
  | .trunc => "trunc" | .nearest => "nearest" | .neg => "neg"

/-- The expected Wax expression of the float unary operator `o` on `a`: `-a` for `neg`, and the
method call `a.name()` otherwise. -/
def funopWax (o : Silmaril.Wasm.FloatUnOp) (a : Instr Loc) : Instr Loc :=
  match o with
  | .neg => Convert.mk (.unOp (Convert.L .neg) a)
  | o => Convert.method (funopName o) a []

end Silmaril.Wasm.Wax.Full.Decompile.Param
