module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstElabFrame.Defs

@[expose] public section

/-! # Production elaboration of the located constant-global function body

The body of `gConstAstAt b ls gl` is the single expression `g_0` (`gConstGetAt gl`). `Thms`
proves production `Elab.elabFuncWith` on it, for any config and any environment that binds
`g_0` to an `i32` global. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

end Silmaril.Wasm.Wax.Full.Decompile.Param
