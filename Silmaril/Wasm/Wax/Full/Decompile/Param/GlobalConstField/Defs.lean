module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GlobalStep.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Defs

@[expose] public section

/-! # The lowering step of the `i32` constant global's field

The field of `gConstAst b` (`GlobalConst`) is `global g_0: i32 = <Convert.intLit .i32 b>`.
`Thms` gives its production `lowerField` step for any name, any initializer and any field
context, from the typed literal shape `typedIntLit b …` that checked elaboration returns. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

end Silmaril.Wasm.Wax.Full.Decompile.Param
