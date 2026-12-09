module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Tests

/-! # Public statements and compatibility for `LCallPipeline`

The statement tests quantify over arbitrary function lists. The `good` fixture has two
mutually recursive `i32` functions, a declared local written from a call, and distinct names. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipelineTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValidTests

example : ∀ (fs : List (String × LCFn)), LCTyped fs → (fs.map Prod.fst).Nodup →
    ∀ p, SameUpToLoc p (lcAst fs) → Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  @pipeline_lcAst_total

example : ∀ (fs : List (String × LCFn)), LCTyped fs → (fs.map Prod.fst).Nodup →
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  @toOutput_parseBytes_render_lcAst_total

/-- `good` compiles to exactly `lcOutput good`, with every premise discharged. -/
theorem pipeline_good (p : Module Loc) (hp : SameUpToLoc p (lcAst good)) :
    Pipeline.toOutput {} p = .ok (lcOutput good) :=
  pipeline_lcAst_total good typed_good (by decide) p hp

/-- The same from `good`'s rendered bytes. -/
theorem toOutput_bytes_good :
    ∃ s p, Render.render (lcAst good) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput good) :=
  toOutput_parseBytes_render_lcAst_total good typed_good (by decide)

-- Existing callers can still supply the depth proof by name.
example (fs : List (String × LCFn)) (ht : LCTyped fs) (hnd : (fs.map Prod.fst).Nodup)
    (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) (p : Module Loc) (hp : SameUpToLoc p (lcAst fs)) :
    Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  pipeline_lcAst fs ht hnd (hd := hd) p hp

example (fs : List (String × LCFn)) (ht : LCTyped fs) (hnd : (fs.map Prod.fst).Nodup)
    (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  toOutput_parseBytes_render_lcAst fs ht hnd (hd := hd)

/-- The conditional form, with only the lowering obligation as a hypothesis. -/
example (hT : Task.lcFnBodies good) (p : Module Loc) (hp : SameUpToLoc p (lcAst good)) :
    Pipeline.toOutput {} p = .ok (lcOutput good) :=
  pipeline_lcAst_of_task good typed_good (by decide) hT p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipelineTests
