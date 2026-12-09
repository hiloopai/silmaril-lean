module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeEntry.Thms

@[expose] public section

/-! # The constant-tree round trips, with no lowering premise

`CTreeEntry` states the constant-tree entry points with the parser premise discharged by
`parseCTree_holds`, leaving only `Task.lowerCTree t c`. `lowerCTree_of` (`CTreeLowerAt`)
discharges that for every constant tree whose `KTree` embedding has elaboration depth at most
`99998`. This file composes the two. Each statement is the corresponding `*_of_lowerCTree`
theorem with `lowerCTree_of` filled in.

**Structural.** `pipeline_ctreeMod`: production `RoundTrip.pipeline` returns `treeMod t c.code`
itself. That pipeline is decompile, render, parse, lower, resolve and Core projection.
`pipeline_ctreeMod_canonicalReadback`: that output also reads back through canonical Core WAT.

**WAT.** `decompile_compileWat_readback_ctree` covers production decompile, render, then
`Pipeline.compileWat {} .plain`. The resulting WAT reads back through `CoreWat.textCore` as
`treeMod t c.code`. `roundTrip_ctree` is the same chain as one `Option` computation.

**Boundary.**
* The depth bound is genuine: production elaboration and lowering stop at fuel `100000`.
* Byte-level entry (`decompileBytes`) and explicit `return` bodies are not covered here.
* These are structural, not semantic. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- **The production pipeline returns every constant-tree module** within production fuel. -/
theorem pipeline_ctreeMod (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) :
    RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) :=
  pipeline_ctreeMod_of_lowerCTree t c (lowerCTree_of t c hd)

/-- The pipeline's output also reads back through canonical Core WAT. -/
theorem pipeline_ctreeMod_canonicalReadback (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) :
    RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) ∧
      canonicalReadback? (treeMod t c.code) = some (treeMod t c.code) :=
  pipeline_ctreeMod_canonicalReadback_of_lowerCTree t c (lowerCTree_of t c hd)

/-- **Decompile, render, `compileWat`, read back** within production fuel. -/
theorem decompile_compileWat_readback_ctree (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) :
    ∃ a s, Convert.decompile (treeMod t c.code) = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) ∧
      CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) :=
  decompile_compileWat_readback_ctree_of_lowerCTree t c (lowerCTree_of t c hd)

/-- The WAT round trip as one `Option` computation, within production fuel. -/
theorem roundTrip_ctree (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) :
    ((Convert.decompile (treeMod t c.code)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (treeMod t c.code) :=
  roundTrip_ctree_of_lowerCTree t c (lowerCTree_of t c hd)

end Silmaril.Wasm.Wax.Full.Decompile.Param
