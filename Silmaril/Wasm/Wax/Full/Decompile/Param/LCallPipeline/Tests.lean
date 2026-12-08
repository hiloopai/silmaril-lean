module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Tests

/-! # Checks: `pipeline_lcAst_of_task` on `LCallValid`'s `good` instance

Typing and distinct names of `good` are discharged here (kernel `decide`). The lowering obligation
`Task.lcFnBodies good` stays an explicit hypothesis, exactly as in the theorem. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipelineTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValidTests

/-- `good` compiles to `lcOutput good`, given only the lowering obligation. -/
example (hT : Task.lcFnBodies good) (p : Module Loc) (hp : SameUpToLoc p (lcAst good)) :
    Pipeline.toOutput {} p = .ok (lcOutput good) :=
  pipeline_lcAst_of_task good typed_good (by decide) hT p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipelineTests
