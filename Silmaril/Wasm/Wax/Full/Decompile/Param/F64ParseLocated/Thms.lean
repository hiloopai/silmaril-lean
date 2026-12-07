module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F64ParseLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF64ParseLocated

/-! # The parsed `f64` constant module is the located template

`FloatModuleParse` reads the decompiled `f64` constant module back only up to locations
(`sourcePrefix_constF64_sameUpToLoc`). This topic shows the parse returns exactly
`constF64AstAt b ls`: the same module with every location a `ConstLocs` slot and every hint
literally `{}`. The hints are proved, not assumed: the body uses
`FloatSignedLocated.reloc_signedFloat_inv`, and the shell uses the shared `ConstReloc` inversions
(including `ConstReloc.hints_inv`).

* `constF64AstAt_dummy`: at `ConstLocs.dummy`, the template is the decompiled module.
* `constF64AstAt_of_reloc`, `constF64AstAt_of_sameUpToLoc`: a module that relocates to, or is
  `SameUpToLoc` as, the decompiled `f64` module is `constF64AstAt b ls` for some `ls`.
* `parseString_render_constF64_located`: production render, then production `parseString`,
  gives exactly `constF64AstAt b ls`.
* `sourcePrefix_constF64_located`: production `RoundTrip.sourcePrefix (constF64 b)` (decompile,
  render, parse) is `.ok (constF64AstAt b ls)` for some `ls`, for every `b : BitVec 64`.

**Scope.** Parse-back only. No elaboration, lowering, `compileCore`, pipeline, byte or WAT claim;
those belong to the `f64` elaboration lane. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F64ParseLocated

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- At `ConstLocs.dummy`, the located `f64` template is the decompiled module. -/
theorem constF64AstAt_dummy (b : BitVec 64) :
    constF64AstAt b .dummy = constModuleAst .f64 (Convert.floatLit .f64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64ParseLocated.constF64AstAt_dummy b

/-- A module relocating to the dummy-located `f64` template is the template at some locations. -/
theorem constF64AstAt_of_reloc (b : BitVec 64) {p : Module Loc}
    (H : relocModule Loc.dummy p = constF64AstAt b .dummy) :
    ∃ ls, p = constF64AstAt b ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64ParseLocated.constF64AstAt_of_reloc b H

/-- A module `SameUpToLoc` as the decompiled `f64` module is the located template. -/
theorem constF64AstAt_of_sameUpToLoc (b : BitVec 64) {p : Module Loc}
    (h : SameUpToLoc p (constModuleAst .f64 (Convert.floatLit .f64 b))) :
    ∃ ls, p = constF64AstAt b ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64ParseLocated.constF64AstAt_of_sameUpToLoc b h

/-- Render, then `parseString`, returns exactly the located template. -/
theorem parseString_render_constF64_located (b : BitVec 64) :
    ∃ s ls, Render.render (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok s ∧
      parseString s = .ok (constF64AstAt b ls) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64ParseLocated.parseString_render_constF64_located b

/-- **The source prefix of `f64.const b` is the located template.** -/
theorem sourcePrefix_constF64_located (b : BitVec 64) :
    ∃ ls, RoundTrip.sourcePrefix (constF64 b) = .ok (constF64AstAt b ls) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64ParseLocated.sourcePrefix_constF64_located b

end Silmaril.Wasm.Wax.Full.Decompile.Param.F64ParseLocated
