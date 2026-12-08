module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Tests

/-! # Checks: `LCallPipeline` on `LCallValid`'s `good` instance

`good` has two mutually recursive `i32` functions, a declared local written from a call, and
distinct names. Every premise of `pipeline_lcAst` is decided by the kernel here: typing
(`typed_good`), distinct names, and `LCallBody`'s dispatch cap. So production `toOutput` of any
module equal to `lcAst good` up to locations, and of its rendered bytes, is exactly
`lcOutput good`. The conditional form is also applied, with `Task.lcFnBodies good` left as a
hypothesis. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipelineTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValidTests

/-- `good` compiles to exactly `lcOutput good`, with every premise discharged. -/
theorem pipeline_good (p : Module Loc) (hp : SameUpToLoc p (lcAst good)) :
    Pipeline.toOutput {} p = .ok (lcOutput good) :=
  pipeline_lcAst good typed_good (by decide) (by decide) p hp

/-- The same from `good`'s rendered bytes. -/
theorem toOutput_bytes_good :
    ∃ s p, Render.render (lcAst good) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput good) :=
  toOutput_parseBytes_render_lcAst good typed_good (by decide) (by decide)

/-- The conditional form, with only the lowering obligation as a hypothesis. -/
example (hT : Task.lcFnBodies good) (p : Module Loc) (hp : SameUpToLoc p (lcAst good)) :
    Pipeline.toOutput {} p = .ok (lcOutput good) :=
  pipeline_lcAst_of_task good typed_good (by decide) hT p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipelineTests
