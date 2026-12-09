module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstField.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Defs

@[expose] public section

/-! # The located constant global's field step, with the constant check discharged

The global field of the located template `gConstAstAt b ls gl` (#8941) is
`⟨.global ⟨"g_0", gl.gId⟩ false (some .i32) (intLitAt b ls.lo ls.lop ls.li) [], gl.gField⟩`.
`Thms` gives its production `lowerField` step with `Check.constant` proved (#8946), not assumed.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

end Silmaril.Wasm.Wax.Full.Decompile.Param
