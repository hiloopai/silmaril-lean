module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CallModule.Defs

@[expose] public section

/-! # Generated flat calls as `BodyModuleParse` call specifications

`genSpec c` is the `CallSpec` (callee, first argument, further arguments) of the flat generated
call `c = (j, k, ks)`: `(f_j, x_k, [x_k', …])`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The `CallSpec` of a flat generated call. -/
def genSpec (c : FlatCall) : CallSpec :=
  (Convert.funcName c.1, Convert.localName c.2.1, c.2.2.map Convert.localName)

end Silmaril.Wasm.Wax.Full.Decompile.Param
