module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParseBack.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeCompileWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWat.Thms

/-! # The constant-tree entry points, with only `Task.lowerCTree` outstanding

`parseCTree_holds` (`CTreeParseBack`) discharges the parser premise everywhere. Each statement
here is an existing theorem with its `Task.parseCTree t c` argument filled in.

**No premise.**
* `sourcePrefix_ctreeMod`: the production source prefix of `treeMod t c.code` returns
  `ctreeAst t c` up to locations. `RoundTrip.sourcePrefix` is the actual production chain:
  decompile, render, then `parseString`. This holds for every integer type and every
  constant tree.

**Only `Task.lowerCTree t c`** (the lowering lane's open premise, not discharged here).
* `pipeline_ctreeMod_of_lowerCTree`: `RoundTrip.pipeline` returns `treeMod t c.code`.
* `pipeline_ctreeMod_canonicalReadback_of_lowerCTree`: that output also reads back through
  canonical Core WAT.
* `decompile_compileWat_readback_ctree_of_lowerCTree`: production decompile and render, then
  `Pipeline.compileWat {} .plain`. The resulting Wax WAT reads back through `CoreWat.textCore` as
  `treeMod t c.code`.
* `roundTrip_ctree_of_lowerCTree`: the same chain as one `Option` computation.

The intermediate `compileWat` forms (`compileWat_render_ctreeAst_of`,
`compileWat_readback_ctree_of`) are covered by the decompile-level statement and are not
restated. Nothing here implements or claims lowering.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- **The production source prefix** returns every constant-tree module's AST, up to locations. -/
theorem sourcePrefix_ctreeMod (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ∃ p, RoundTrip.sourcePrefix (treeMod t c.code) = .ok p ∧ SameUpToLoc p (ctreeAst t c) :=
  sourcePrefix_ctreeMod_of t c (parseCTree_holds t c)

/-- The production pipeline returns every constant-tree module, given only the lowering premise. -/
theorem pipeline_ctreeMod_of_lowerCTree (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hL : Task.lowerCTree t c) :
    RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) :=
  pipeline_ctreeMod_of t c (parseCTree_holds t c) hL

/-- The pipeline's output also reads back through canonical Core WAT, given only the lowering
premise. -/
theorem pipeline_ctreeMod_canonicalReadback_of_lowerCTree (t : Silmaril.Wasm.IntType)
    (c : CTree t) (hL : Task.lowerCTree t c) :
    RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) ∧
      canonicalReadback? (treeMod t c.code) = some (treeMod t c.code) :=
  pipeline_ctreeMod_canonicalReadback_of t c (parseCTree_holds t c) hL

/-- **Decompile, render, `compileWat`, read back**, given only the lowering premise. -/
theorem decompile_compileWat_readback_ctree_of_lowerCTree (t : Silmaril.Wasm.IntType)
    (c : CTree t) (hL : Task.lowerCTree t c) :
    ∃ a s, Convert.decompile (treeMod t c.code) = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) ∧
      CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) :=
  decompile_compileWat_readback_ctree_of t c (parseCTree_holds t c) hL

/-- The round trip as one `Option` computation, given only the lowering premise. -/
theorem roundTrip_ctree_of_lowerCTree (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hL : Task.lowerCTree t c) :
    ((Convert.decompile (treeMod t c.code)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (treeMod t c.code) :=
  roundTrip_ctree_of t c (parseCTree_holds t c) hL

end Silmaril.Wasm.Wax.Full.Decompile.Param
