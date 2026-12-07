module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatConstWat

/-! # The lowered float-constant module: Wax's `.plain` WAT, and `textCore` back, both widths

This is the module-level consumer of the shared spelling interfaces (`FloatSpellingReader`,
`FloatSpellingPrinter`) and of `FloatConstLine`. It has **no premise** and holds for **any**
`t : FloatType` and `b : BitVec t.width`. That is the f32/f64 generalization of the
f32-only `F32Wat`/`F32WatReadback` (#9407, #9410), whose files are not changed.

* `renderModule_floatLowered`: Wax's production printer `Wat.renderModule .plain` on the lowered
  module `floatLowered t b` returns exactly `floatWatText t b`.
* `sexpWatFullExec_floatWatText`: the production WAT reader reads that text as `floatWaxTree t b`.
* `parseSupported_floatWaxTree`: production `parseSupported?` reads that tree as exactly
  `constModule (.num (.float t)) (.floatConst t b)`.
* **`textCore_floatWatText`**: hence production `CoreWat.textCore (floatWatText t b)` returns
  exactly that Core module, for both widths and every bit pattern, with exact bits.

**Scope.** This starts from the *lowered* module (the WAT path). It does not elaborate or lower
an f64 Wax source, and makes no claim about `compileWat` on an f64 source. That stays with the
f64 lane, which can compose its lowering result with `renderModule_floatLowered`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstWat

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

theorem renderModule_floatLowered (t : FloatType) (b : BitVec t.width) :
    Wat.renderModule .plain (floatLowered t b) = .ok (floatWatText t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstWat.renderModule t b

theorem sexpWatFullExec_floatWatText (t : FloatType) (b : BitVec t.width) :
    sexpWatFullExec? .core3 (floatWatText t b) = some (floatWaxTree t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstWat.sexpWatFullExec t b

theorem parseSupported_floatWaxTree (t : FloatType) (b : BitVec t.width) :
    Binaryen.Toolkit.Wat.parseSupported? (floatWaxTree t b) =
      some (constModule (.num (.float t)) (.floatConst t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstWat.parseSupported_c t b

/-- **Production `textCore` read-back** of Wax's float-constant module text, both widths. -/
theorem textCore_floatWatText (t : FloatType) (b : BitVec t.width) :
    CoreWat.textCore (floatWatText t b) = some (constModule (.num (.float t)) (.floatConst t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstWat.textCore t b

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstWat
