module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamRender
import all Init.Data.Range.Basic

@[expose] public section

/-! # The production parser on the constant template's token stream (token-conditional)

`parseTokens_constToks` holds for **every** `b : BitVec 32`. The production `parseTokens` reads the
located token stream `LexInt.constToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)` back as
`constAst b` up to locations: after `relocModule Loc.dummy` the two are equal. `parse_pos` and
`parse_neg` are the two literal shapes, with the digit string `toString n` arbitrary.

**This is a token-stream theorem, not a `parseString` result.** It says nothing about `lex`.
That the production lexer turns `constText b` into exactly this stream,
`lex (constText b).toUTF8 = .ok (LexInt.constToks …)`, is a separate, still-open equation
owned by the lexer lane (`LexInt`). Only the composition of the two would state
`parseString (constText b)`.

The proof is kernel evaluation through the production parser. It needs
`import all Init.Data.Range.Basic` so that the parser's range loops unfold across the module
boundary. The token stream is the shared definition `LexInt.constToks`; this file defines no
second token model.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A non-negative literal's token stream parses to `astPos n`, up to locations. -/
theorem parse_pos (n : Nat) :
    (parseTokens (LexInt.constToks false (toString n))).map (relocModule Loc.dummy) =
      .ok (astPos n) := by
  have hr : "run".toUTF8.toList = [114, 117, 110] :=
    Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.run_bytes
  rw [astPos, typeName_zero, funcName_zero, Decompile.Convert.stringAttr, hr]
  with_unfolding_all rfl

/-- A negative literal's token stream (`-` then the digits) parses to `astNeg n`, up to
locations. -/
theorem parse_neg (n : Nat) :
    (parseTokens (LexInt.constToks true (toString n))).map (relocModule Loc.dummy) =
      .ok (astNeg n) := by
  have hr : "run".toUTF8.toList = [114, 117, 110] :=
    Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.run_bytes
  rw [astNeg, typeName_zero, funcName_zero, Decompile.Convert.stringAttr, hr]
  with_unfolding_all rfl

/-- **Token-conditional parser readback**, for every literal. -/
theorem parseTokens_constToks (b : BitVec 32) :
    (parseTokens (LexInt.constToks (decide (b.toInt < 0)) (toString b.toInt.natAbs))).map
      (relocModule Loc.dummy) = .ok (constAst b) := by
  rw [constAst_eq]
  by_cases h : b.toInt < 0
  · have e : b.toInt.natAbs = (-b.toInt).toNat := by omega
    simp only [h, ↓reduceIte, decide_true, e]
    exact parse_neg _
  · have e : b.toInt.natAbs = b.toInt.toNat := by omega
    simp only [h, ↓reduceIte, decide_false, e]
    exact parse_pos _

end Silmaril.Wasm.Wax.Full.Decompile.Param
