module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.FoldTreeThms
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip.Convert

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm.Wax.Full.Decompile

theorem singleI32Const_convert_forest :
    match Stack.foldModule? singleI32Const with
    | some [body] =>
        Convert.forest singleI32Const.typeDefinitions 1 body =
          .ok ([Convert.intLit .i32 (BitVec.ofNat 32 7)], [])
    | _ => False :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_convert_forest

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
