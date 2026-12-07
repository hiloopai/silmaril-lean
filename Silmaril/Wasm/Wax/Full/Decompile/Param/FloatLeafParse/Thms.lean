module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatLeafParse

/-! # Float leaves at every precedence level, read by production `operand`

`operand_fleafKinds` is the float counterpart of `CTreeLeafParse.operand_leafKinds` (#9044), the
first open parser stage for float leaves inside expression trees (`ETree.flt`). For every float
type `t`, level `p` and bit pattern `b`, if the tokens from `i` are `fleafKinds t p b ++ u :: r`,
then production `operand ts (n + 6)` reads exactly the leaf and returns `floatWax t b` up to
locations.
* The cursor, token locations and suffix are arbitrary. The fuel is `n + 6` for every `n`.
* The follower `u` is constrained only for the unparenthesized form:
  `fleafParen t p b = false → Stops 13 u`. Any operator or terminator of the enclosing tree
  satisfies this; `CTreeLeafParse.stops_mono` lifts a caller's `Stops p u`.
* All value classes are covered, because the theorem holds for every `b`: zero, `-0`,
  subnormal, normal, `±inf` and NaN with any payload, at both widths.

The `f32` leaf reuses `FloatInner.expr_float_signed_colon` with #8735's `:` tail-stop and
`CTreeParse.operand_ascribed`. The `f64` leaf reuses `FloatParse.expr_float_signed`,
`CTreeLeafParse.operand_paren_any`, and a level-13 negative operand cursor.

Scope: one leaf. The float operators of `ETree` (`fbin`, `fcmp`, `funop`), method receivers, and
the lexer theorem for `fleafKinds` are not covered. This is parsing only, with no typing,
resolution or elaboration claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **A float leaf at every level.** Production `operand` reads `fleafKinds t p b` as
`floatWax t b`, up to locations. -/
theorem operand_fleafKinds (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width)
    {ts : Array LToken} {i n : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = fleafKinds t p b ++ u :: r)
    (hu : fleafParen t p b = false → Stops 13 u) :
    ∃ x, frun (operand ts (n + 6)) i = .ok ((x, .plain), i + (fleafKinds t p b).length) ∧
      relocInstr Loc.dummy x = floatWax t b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.frun_operand_fleafKinds t p b h hu

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse
