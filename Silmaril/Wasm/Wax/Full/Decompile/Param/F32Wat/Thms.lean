module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32Wat

/-! # Wax's own `.plain` WAT for the decompiled `f32` constant, every bit pattern

This is the f32 analogue of `ConstIntWat`. It has **no premise**, and every theorem holds for
every `b : BitVec 32`: signed zeros, subnormals, normals, infinities and every NaN payload.

* `plainWord_f32Text`: the decompiler's constant text `f32Text b` (sign and magnitude) is a
  nonempty run of WAT identifier characters, at most 16 long. So Wax's printer emits it as one
  flat word on the body line, within the 78-column margin.
* `renderModule_constF32Lowered`: Wax's production printer `Wat.renderModule .plain` on the lowered
  module `constF32Lowered (f32Text b)` (#9388) returns exactly `constF32WatText b`:
  ```
  (type $t_0 (func (result f32)))
  (func $f_0 (export "run") (type $t_0) (result f32)
    f32.const <f32Text b>
  )
  ```
  The pre-layout passes (`expandChecked`, `declareRefs`, `Aliases.expand`) leave the module
  unchanged.
* `compileWat_render_constF32`: production `Pipeline.compileWat {} .plain` on the rendered
  decompiled source `Render.render (constModuleAst .f32 (Convert.floatLit .f32 b))` returns
  exactly `constF32WatText b`. It goes through the shared seam `compileWat_of_parse_lower`, with
  the located parse (#8770, #9393) and the located lowering (#9388).

**Not covered:** reading this text back (`CoreWat.textCore`), any bytes composition, and `f64`.
The text is Wax's identifier-form WAT, not the canonical Core WAT of `NumWat`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem plainWord_f32Text (b : BitVec 32) :
    PlainWord (F32ModuleLower.f32Text b) ∧ (F32ModuleLower.f32Text b).length ≤ 16 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Wat.plainWord_f32Text b

/-- **Wax's native printer** on the lowered `f32` constant module. -/
theorem renderModule_constF32Lowered (b : BitVec 32) :
    Wat.renderModule .plain (F32ModuleLower.constF32Lowered (F32ModuleLower.f32Text b)) =
      .ok (constF32WatText b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Wat.renderModule b

/-- **Production `compileWat`** on the decompiler's rendered `f32` source, with no premise. -/
theorem compileWat_render_constF32 (b : BitVec 32) :
    ∃ s, Render.render (constModuleAst .f32 (Decompile.Convert.floatLit .f32 b)) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (constF32WatText b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Wat.compileWat_render_constF32 b

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat
