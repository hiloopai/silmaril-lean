module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxCore.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowerAt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxCore

@[expose] public section

/-! # Nested `STree` production WAX source to Core

The production WAX parser, lowerer, resolver and Core projection return the exact `Wasm.Module`
for the canonical `STree` shell. The `_of_lower` equations isolate the located lowering premise;
the specializations use the structural depth bound in the published `lowerModule_sTree` proof.
There is no caller-supplied fuel. The result is structural equality of Core modules.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Parse the rendered WAX text and compile it to the exact Core module, given located lowering. -/
theorem compileCore_stModule_of_lower (e : STree) (hl : Task.lowerSTree e) :
    ∃ p, parseString (stModuleText e) = .ok p ∧
      RoundTrip.compileCore p = .ok (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxCore.compileCore_stModule_of_lower e hl

/-- Decompile, render, parse and compile to the exact input Core module, given located lowering. -/
theorem pipeline_stTree_of_lower (e : STree) (hl : Task.lowerSTree e) :
    RoundTrip.pipeline (treeMod .i32 (stCode e)) = .ok (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxCore.pipeline_stTree_of_lower e hl

/-- WAX text to exact Core within the published located driver's structural depth bound. -/
theorem compileCore_stModule_of_depth (e : STree) (hd : e.elabDepth + 2 ≤ Lower.dispatchFuel) :
    ∃ p, parseString (stModuleText e) = .ok p ∧
      RoundTrip.compileCore p = .ok (treeMod .i32 (stCode e)) :=
  compileCore_stModule_of_lower e (lowerModule_sTree e hd)

/-- Exact Core round trip within the published located driver's structural depth bound. -/
theorem pipeline_stTree_of_depth (e : STree) (hd : e.elabDepth + 2 ≤ Lower.dispatchFuel) :
    RoundTrip.pipeline (treeMod .i32 (stCode e)) = .ok (treeMod .i32 (stCode e)) :=
  pipeline_stTree_of_lower e (lowerModule_sTree e hd)

end Silmaril.Wasm.Wax.Full.Decompile.Param
