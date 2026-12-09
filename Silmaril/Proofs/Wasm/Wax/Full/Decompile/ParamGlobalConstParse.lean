module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamRender
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstSource
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in `ParamParse`).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the production parser on the constant-global token stream -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem parse_pos (n : Nat) :
    (parseTokens (gConstToks false (toString n))).map (relocModule Loc.dummy) =
      .ok (gAstPos n) := by
  have hr : "run".toUTF8.toList = [114, 117, 110] := Proofs.Wasm.Wax.Full.Decompile.Param.run_bytes
  rw [gAstPos, typeName_zero, funcName_zero, GlobalConstSource.globalName_zero,
    Decompile.Convert.stringAttr, hr]
  with_unfolding_all rfl

theorem parse_neg (n : Nat) :
    (parseTokens (gConstToks true (toString n))).map (relocModule Loc.dummy) =
      .ok (gAstNeg n) := by
  have hr : "run".toUTF8.toList = [114, 117, 110] := Proofs.Wasm.Wax.Full.Decompile.Param.run_bytes
  rw [gAstNeg, typeName_zero, funcName_zero, GlobalConstSource.globalName_zero,
    Decompile.Convert.stringAttr, hr]
  with_unfolding_all rfl

theorem parseTokens_gConstToks (b : BitVec 32) :
    (parseTokens (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs))).map
      (relocModule Loc.dummy) = .ok (gConstAst b) := by
  rw [GlobalConstSource.gConstAst_eq]
  by_cases h : b.toInt < 0
  · have e : b.toInt.natAbs = (-b.toInt).toNat := by omega
    simp only [h, ↓reduceIte, decide_true, e]
    exact parse_neg _
  · have e : b.toInt.natAbs = b.toInt.toNat := by omega
    simp only [h, ↓reduceIte, decide_false, e]
    exact parse_pos _

theorem parseGConst (b : BitVec 32) : Task.parseGConst b := by
  have h := parseTokens_gConstToks b
  cases hp : parseTokens (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    have hr : relocModule Loc.dummy p = gConstAst b := by simpa [Except.map] using h
    refine ⟨p, hp, (sameUpToLoc_iff Loc.dummy).mpr ?_⟩
    rw [← hr, relocModule_relocModule]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstParse
