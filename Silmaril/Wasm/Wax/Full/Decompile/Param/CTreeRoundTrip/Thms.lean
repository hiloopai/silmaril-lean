module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeEntry.Thms

@[expose] public section

/-! # The constant-tree round trips, with no lowering premise

`CTreeEntry` states the constant-tree entry points with the parser premise discharged by
`parseCTree_holds`, leaving only `Task.lowerCTree t c`. `lowerCTree_total` (`CTreeLowerAt`)
discharges that for every constant tree. `compileWat_mode_ctreeText_total` pins the exact output of
both `.wax` and `.plain` on canonical rendered source. `compileWat_mode_core_ctreeText_total`
also gives structural Core equality
between Silmaril's WAT reader and the production source round trip, at arbitrary depth.

**Structural.** `pipeline_ctreeMod`: production `RoundTrip.pipeline` returns `treeMod t c.code`
itself. That pipeline is decompile, render, parse, lower, resolve and Core projection.
`pipeline_ctreeMod_canonicalReadback`: that output also reads back through canonical Core WAT.

**WAT.** `decompile_compileWat_readback_ctree` covers production decompile, render, then
`Pipeline.compileWat {} .plain`. The resulting WAT reads back through `CoreWat.textCore` as
`treeMod t c.code`. `roundTrip_ctree_total` is the same chain as one `Option` computation
without a depth premise.

**Boundary.**
* Older signatures keep their depth premise for compatibility.
* Byte-level entry (`decompileBytes`) and explicit `return` bodies are not covered here.
* These are structural, not semantic. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- Both production modes emit the same exact WAT for the source printed by `render_ctreeAst`. -/
theorem compileWat_mode_ctreeText_total (mode : Wat.Mode) (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Pipeline.compileWat {} mode (String.ofList (ctreeText t c)).toUTF8 = .ok (ctreeWaxText t c) := by
  obtain ⟨s, hr, hw⟩ :=
    compileWat_mode_render_ctreeAst_of mode t c (parseCTree_holds t c) (lowerCTree_total t c)
  rw [render_ctreeAst] at hr
  cases hr; exact hw

/-- Plain-mode specialization. -/
theorem compileWat_ctreeText_total (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Pipeline.compileWat {} .plain (String.ofList (ctreeText t c)).toUTF8 = .ok (ctreeWaxText t c) :=
  compileWat_mode_ctreeText_total .plain t c

/-- In either mode, the WAT lexer and supported-module parser recover the source pipeline's Core. -/
theorem compileWat_mode_core_ctreeText_total (mode : Wat.Mode) (t : Silmaril.Wasm.IntType) (c : CTree t) :
    (Pipeline.compileWat {} mode (String.ofList (ctreeText t c)).toUTF8).toOption.bind
        CoreWat.textCore = some (treeMod t c.code) ∧
      RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) := by
  rw [compileWat_mode_ctreeText_total]
  exact ⟨textCore_ctreeWaxText t c, pipeline_ctreeMod_of_lowerCTree t c (lowerCTree_total t c)⟩

/-- Plain-mode specialization of internal Core agreement. -/
theorem compileWat_core_ctreeText_total (t : Silmaril.Wasm.IntType) (c : CTree t) :
    (Pipeline.compileWat {} .plain (String.ofList (ctreeText t c)).toUTF8).toOption.bind
        CoreWat.textCore = some (treeMod t c.code) ∧
      RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) :=
  compileWat_mode_core_ctreeText_total .plain t c

/-- Bounded compatibility form of the production source pipeline equation. -/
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

/-- **Decompile, render, `compileWat`, read back** (bounded compatibility form). -/
theorem decompile_compileWat_readback_ctree (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) :
    ∃ a s, Convert.decompile (treeMod t c.code) = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) ∧
      CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) :=
  decompile_compileWat_readback_ctree_of_lowerCTree t c (lowerCTree_of t c hd)

/-- The production round trip through plain WAT succeeds for every constant tree. -/
theorem roundTrip_ctree_total (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ((Convert.decompile (treeMod t c.code)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (treeMod t c.code) :=
  roundTrip_ctree_of_lowerCTree t c (lowerCTree_total t c)

/-- Bounded compatibility form of `roundTrip_ctree_total`. -/
theorem roundTrip_ctree (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) :
    ((Convert.decompile (treeMod t c.code)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (treeMod t c.code) :=
  let _ := hd
  roundTrip_ctree_total t c

end Silmaril.Wasm.Wax.Full.Decompile.Param
