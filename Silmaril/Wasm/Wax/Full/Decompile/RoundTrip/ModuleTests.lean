module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ModuleThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile

example :
    Convert.funcTypeOf singleI32Const ⟨⟨0, by decide⟩⟩ =
      .ok ⟨[], [Wasm.ValType.num (.int .i32)]⟩ :=
  singleI32Const_funcTypeOf

example :
    match singleI32Const.types with
    | [r] => Convert.typeField 0 r = .ok singleI32Const_typeField
    | _ => False :=
  singleI32Const_typeField_eq

example : Convert.loweredExports singleI32Const 0 0 = singleI32Const.exports :=
  singleI32Const_export_order

example :
    ∃ v, Input.ofModule singleI32Const = .ok v ∧
      Convert.decompile singleI32Const = .ok singleI32Const_decompiled :=
  singleI32Const_decompile

example :
    match singleI32Const.funcs with
    | [f] =>
        Convert.funcField singleI32Const 0 f
            [singleI32Const_foldTree] = .ok singleI32Const_funcField
    | _ => False :=
  singleI32Const_funcField_eq

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests
