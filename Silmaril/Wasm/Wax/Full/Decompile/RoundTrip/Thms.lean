module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full

theorem singleI32Const_inhabited : SingleI32Const singleI32Const := rfl

theorem pipeline_eq_compileCore (m : Wasm.Module) (d : Module Loc) (s : String) (p : Module Loc)
    (hd : Convert.decompile m = .ok d) (hr : Render.render d = .ok s)
    (hp : Full.parseString s = .ok p) :
    pipeline m = compileCore p := by
  simp [pipeline, Except.bind, Except.mapError, hd, hr, hp]

theorem singleI32Const_pipeline_isExact : pipelineIsSingleI32Const = true := by
  decide

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
