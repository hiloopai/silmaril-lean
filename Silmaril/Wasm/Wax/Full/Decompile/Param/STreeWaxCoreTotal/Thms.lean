module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxCore.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxCore.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowerTotal.Thms

/-! # Exact production WAX-to-Core round trip for every `STree`

The total located module equation discharges `Task.lowerSTree` in the canonical two-parameter
`i32` shell. The production source pipeline returns the original Core module for every tree. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The rendered WAX source parses and compiles to the exact canonical Core module. -/
theorem compileCore_stModule (e : STree) :
    ∃ p, parseString (stModuleText e) = .ok p ∧
      RoundTrip.compileCore p = .ok (treeMod .i32 (stCode e)) :=
  compileCore_stModule_of_lower e (lowerModule_sTree_total e)

/-- Decompile, render, parse, and compile back to exactly the original Core module. -/
theorem pipeline_stTree (e : STree) :
    RoundTrip.pipeline (treeMod .i32 (stCode e)) = .ok (treeMod .i32 (stCode e)) :=
  pipeline_stTree_of_lower e (lowerModule_sTree_total e)

end Silmaril.Wasm.Wax.Full.Decompile.Param
