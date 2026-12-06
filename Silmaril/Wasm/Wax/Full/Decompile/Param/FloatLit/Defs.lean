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
constant; reading the spelling back (float text readback) is not covered. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The expected Wax expression of the float constant `b` of type `t`. -/
def floatWax : (t : Silmaril.Wasm.FloatType) → BitVec t.width → Instr Loc
  | .f32, b => ascribed .f32 (signed (floatNeg 8 23 b.toNat) (.float (floatMag 8 23 b.toNat)))
  | .f64, b => signed (floatNeg 11 52 b.toNat) (.float (floatMag 11 52 b.toNat))

end Silmaril.Wasm.Wax.Full.Decompile.Param
