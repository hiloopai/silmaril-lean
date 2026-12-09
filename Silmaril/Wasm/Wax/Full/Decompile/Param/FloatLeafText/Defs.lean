module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Defs

@[expose] public section

/-! # The rendered text of a float leaf at every precedence level

`fleafText t p b` is the text production `Render.expr n p` prints for `floatWax t b`:
* `f32`: `(±mag : f32)`;
* `f64`: `mag`, `-mag`, or `(-mag)` when `fleafParen .f64 p b`.

`±mag` is the production sign and magnitude (`floatNeg`, `floatMag`). `FleafFollow t p b c`
lists the scalars that may follow the leaf here: a space, `)` or `;`, and `.` after a
parenthesized leaf.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The rendered text of the float leaf at level `p`. -/
def fleafText : (t : Silmaril.Wasm.FloatType) → Nat → BitVec t.width → List Char
  | .f32, _, b => '(' :: ((if floatNeg 8 23 b.toNat then ['-'] else []) ++
      (floatMag 8 23 b.toNat).toList ++ " : f32)".toList)
  | .f64, p, b =>
    if fleafParen .f64 p b then '(' :: '-' :: ((floatMag 11 52 b.toNat).toList ++ [')'])
    else (if floatNeg 11 52 b.toNat then ['-'] else []) ++ (floatMag 11 52 b.toNat).toList

/-- The scalars this lane covers after a float leaf. -/
def FleafFollow (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width) (c : Char) : Prop :=
  c = ' ' ∨ c = ')' ∨ c = ';' ∨ (fleafParen t p b = true ∧ c = '.')

end Silmaril.Wasm.Wax.Full.Decompile.Param
