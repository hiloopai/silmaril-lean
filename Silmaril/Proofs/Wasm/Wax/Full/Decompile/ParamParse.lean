module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamRender
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the production parser on the constant template's token stream -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- A non-negative literal's token stream parses to `astPos n`, up to locations. -/
theorem parse_pos (n : Nat) :
    (parseTokens (LexInt.constToks false (toString n))).map (relocModule Loc.dummy) =
      .ok (astPos n) := by
  have hr : "run".toUTF8.toList = [114, 117, 110] :=
    run_bytes
  rw [astPos, typeName_zero, funcName_zero, Decompile.Convert.stringAttr, hr]
  with_unfolding_all rfl

/-- A negative literal's token stream (`-` then the digits) parses to `astNeg n`, up to
locations. -/
theorem parse_neg (n : Nat) :
    (parseTokens (LexInt.constToks true (toString n))).map (relocModule Loc.dummy) =
      .ok (astNeg n) := by
  have hr : "run".toUTF8.toList = [114, 117, 110] :=
    run_bytes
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

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
