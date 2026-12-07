module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesCompileWat

/-! # Production `compileWat` on the rendered multi-function KTree profile

**No conditions** (`occModule_ktreesAst`). The profile's AST `ktreesAst fs` has no conditional
annotations, for every `fs`: there are none in either type field, in any function field, or in
any tree body, whether calls, rotations or literals.

**The seam** (`compileWat_render_ktreesAst`). The decompiler's rendering of `ktreesAst fs`
renders successfully to some source `s`. Production `Pipeline.compileWat {} .plain` on
`s.toUTF8` is exactly Wax's native `.plain` printer applied to the lowered model,
`(Wat.renderModule .plain (ktreesLowered fs)).mapError .encode`. The premises are distinct
export names, `callsOk fs` and the depth bound `elabDepth ≤ 99998`. The parse
(`parseString_render_ktreesAst`) and the lowering (`lowerKTrees_of_ktreesElabsTo`,
`ktreesElabsTo_of_depth`) are already discharged, and the shared seam
`compileWat_of_parse_lower` puts them together.

**Not claimed.** This file does not give the text that `Wat.renderModule .plain (ktreesLowered fs)`
produces, nor that it succeeds, nor any `CoreWat.textCore` read-back. Those are separate
increments. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The profile's AST has no conditional annotations. -/
theorem occModule_ktreesAst (fs : List (String × KFn)) :
    Conditions.occModule (ktreesAst fs) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat.occModule_ktreesAst fs

/-- **Production `compileWat` on the rendered profile** is the native `.plain` printer on the
lowered model. -/
theorem compileWat_render_ktreesAst (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hcalls : callsOk fs = true) (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    ∃ s, Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (ktreesLowered fs)).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat.compileWat_render fs hnd hcalls hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
