module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ModuleThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile

example :
    match singleI32Const.funcs with
    | [f] =>
        Convert.funcField singleI32Const 0 f
            [singleI32Const_foldTree] = .ok singleI32Const_funcField
    | _ => False :=
  singleI32Const_funcField_eq

example :
    ∃ v, Input.ofModule singleI32Const = .ok v ∧
      Convert.decompile singleI32Const = .ok singleI32Const_decompiled :=
  singleI32Const_decompile

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests
