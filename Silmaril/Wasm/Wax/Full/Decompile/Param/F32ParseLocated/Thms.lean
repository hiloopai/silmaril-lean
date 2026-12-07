module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32ParseLocated

/-! # The parsed `f32` constant module is the located template

`F32ModuleParse` (#8770) reads the decompiled `f32` constant module back only up to locations
(`sourcePrefix_constF32_sameUpToLoc`). `F32ModuleLower.constF32AstAt b ls lc` (#9388) is that module
with every location a parameter and every hint literally `{}`. This topic shows the parse returns
exactly such a module. The hints are proved empty from the parse, not assumed: the body
uses `F32ParseLit.reloc_f32LitAt_inv` (#9389), and the shell uses the shared `ConstReloc`
inversions.

* `constF32AstAt_of_reloc`, `constF32AstAt_of_sameUpToLoc`: a module that relocates to, or is
  `SameUpToLoc` as, the decompiled `f32` module is `constF32AstAt b ls lc` for some `ls`, `lc`.
* `parseString_render_constF32_located`: production render, then production `parseString`, gives
  exactly `constF32AstAt b ls lc` for some locations.
* `sourcePrefix_constF32_located`: production `RoundTrip.sourcePrefix (constF32 b)` (decompile,
  render, parse) is `.ok (constF32AstAt b ls lc)` for some locations, for every `b : BitVec 32`.

This is the `f32` analogue of `ParseI64`. **Scope:** parse-back only, with no compile or pipeline
claim; `pipeline_constF32` belongs to the AST lane. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32ParseLocated

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

/-- A module relocating to the dummy-located `f32` template is the template at some locations. -/
theorem constF32AstAt_of_reloc (b : BitVec 32) {p : Module Loc}
    (H : relocModule Loc.dummy p = constF32AstAt b .dummy Loc.dummy) :
    ∃ ls lc, p = constF32AstAt b ls lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLocated.constF32AstAt_of_reloc b H

/-- A module `SameUpToLoc` as the decompiled `f32` module is the located template. -/
theorem constF32AstAt_of_sameUpToLoc (b : BitVec 32) {p : Module Loc}
    (h : SameUpToLoc p (constModuleAst .f32 (Convert.floatLit .f32 b))) :
    ∃ ls lc, p = constF32AstAt b ls lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLocated.constF32AstAt_of_sameUpToLoc b h

/-- Render, then `parseString`, returns exactly the located template. -/
theorem parseString_render_constF32_located (b : BitVec 32) :
    ∃ s ls lc, Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLocated.parseString_render_constF32_located b

/-- **The source prefix of `f32.const b` is the located template.** -/
theorem sourcePrefix_constF32_located (b : BitVec 32) :
    ∃ ls lc, RoundTrip.sourcePrefix (constF32 b) = .ok (constF32AstAt b ls lc) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLocated.sourcePrefix_constF32_located b

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32ParseLocated
