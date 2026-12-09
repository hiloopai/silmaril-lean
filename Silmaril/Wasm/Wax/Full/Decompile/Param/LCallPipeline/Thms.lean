module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallPipeline

/-! # Production `toOutput` on the `LCall` family

`pipeline_lcAst_total` proves that production `Pipeline.toOutput {} p` returns exactly
`lcOutput fs` at any expression depth when `p` agrees with `lcAst fs` up to locations.
`LCTyped fs` requires each callee to exist and have the caller's width. It supplies
`lcCallsOk fs` for `lowerModule_lcAst_total` and the index bounds for resolution.
Lowering and validation also require distinct export names. The family retains the
local-count bound `2 + nl < 2 ^ 32` in `LCFn.bounded`.

`toOutput_parseBytes_render_lcAst_total` obtains the AST agreement from
`CExprLCall.parseBytes_render_lcAst_same` for the UTF-8 bytes of the rendered WAX source.
Wasm binary encoding and decoding have separate size limits in `LCallBytes`.

The `_of_task` forms take the body obligation `Task.lcFnBodies fs` explicitly. The original
`pipeline_lcAst` and `toOutput_parseBytes_render_lcAst` retain `hd` for existing callers.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production `toOutput` on the `LCall` family, conditional on the lowering obligation
`Task.lcFnBodies fs`**: typed functions with distinct names compile to exactly `lcOutput fs`. -/
theorem pipeline_lcAst_of_task (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hT : Task.lcFnBodies fs) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst fs)) : Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallPipelineP.pipeline_of_task fs ht hnd hT p hp

/-- **From rendered bytes**, still conditional on `Task.lcFnBodies fs`: production `parseBytes`
of the rendered `lcAst fs`, then `toOutput`, returns exactly `lcOutput fs`. -/
theorem toOutput_parseBytes_render_lcAst_of_task (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hT : Task.lcFnBodies fs) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  let ⟨s, p, hr, hb, hp⟩ := CExprLCall.parseBytes_render_lcAst_same fs
  ⟨s, p, hr, hb, pipeline_lcAst_of_task fs ht hnd hT p hp⟩

/-- Typed functions with distinct export names compile to `lcOutput fs` at any depth. -/
theorem pipeline_lcAst_total (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst fs)) : Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallPipelineP.pipeline_total fs ht hnd p hp

/-- Rendering `lcAst fs`, parsing its UTF-8 bytes and compiling yields `lcOutput fs`. -/
theorem toOutput_parseBytes_render_lcAst_total (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  let ⟨s, p, hr, hb, hp⟩ := CExprLCall.parseBytes_render_lcAst_same fs
  ⟨s, p, hr, hb, pipeline_lcAst_total fs ht hnd p hp⟩

/-- Compatibility with the earlier depth-bounded pipeline statement. -/
theorem pipeline_lcAst (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst fs)) : Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallPipelineP.pipeline fs ht hnd hd p hp

/-- Compatibility with the earlier depth-bounded statement for rendered WAX source. -/
theorem toOutput_parseBytes_render_lcAst (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  let ⟨s, p, hr, hb, hp⟩ := CExprLCall.parseBytes_render_lcAst_same fs
  ⟨s, p, hr, hb, pipeline_lcAst fs ht hnd hd p hp⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
