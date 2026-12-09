module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ConvertThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

example :
    match Stack.foldModule? singleI32Const with
    | some [body] =>
        Convert.forest singleI32Const.typeDefinitions 1 body =
          .ok ([Convert.intLit .i32 (BitVec.ofNat 32 7)], [])
    | _ => False :=
  singleI32Const_convert_forest

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests
