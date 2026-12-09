module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GetGlobal.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Defs

@[expose] public section

/-! # The production function step of the located constant-global module

The function field of `gConstAstAt b ls gl` (#8941) is `f_0 : t_0 () -> i32 { g_0 }`, exported
as `run`, with independent locations. `Thms` gives its production second-pass step, with the
body's elaboration as an explicit premise. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The body expression `g_0` of `gConstAstAt b ls gl`. -/
def gConstGetAt (gl : GReadLocs) : Instr Loc := .mk (.get ⟨"g_0", gl.getId⟩) gl.getE {}

end Silmaril.Wasm.Wax.Full.Decompile.Param
