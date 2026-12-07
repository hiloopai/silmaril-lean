module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs

@[expose] public section

/-! # Float leaves at every precedence level

`floatWax t b` is the decompiler's float constant. The production renderer prints it at
precedence `p` as follows, where `±mag` is the production sign and magnitude (`floatNeg`,
`floatMag`):
* `f32`: always `(±mag : f32)`, the parenthesized ascription;
* `f64`, sign bit clear: `mag`;
* `f64`, sign bit set: `-mag` at `p ≤ 12`, and `(-mag)` at `p > 12`.

This holds for every class of value: zero, subnormal, normal, infinity and NaN, including `-0`,
`-inf` and NaN payloads.

`fleafKinds t p b` is that text's token kinds, and `fleafParen t p b` says whether it is
parenthesized. These are the float counterparts of `LexInt.leafKinds` and `leafParen`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- Whether the rendered float leaf at level `p` is parenthesized. -/
def fleafParen : (t : Silmaril.Wasm.FloatType) → Nat → BitVec t.width → Bool
  | .f32, _, _ => true
  | .f64, p, b => floatNeg 11 52 b.toNat && decide (12 < p)

/-- The token kinds of the rendered float leaf at level `p`. -/
def fleafKinds : (t : Silmaril.Wasm.FloatType) → Nat → BitVec t.width → List Token
  | .f32, _, b => f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)
  | .f64, p, b =>
    if fleafParen .f64 p b then .lparen :: (floatSignedKinds true (floatMag 11 52 b.toNat) ++ [.rparen])
    else floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat)

end Silmaril.Wasm.Wax.Full.Decompile.Param
