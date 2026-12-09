module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.BytesThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.BytesTests

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

example : Binary.Core.WithinLocalsLimit singleI32Const :=
  singleI32Const_withinLocalsLimit

example {b : ByteArray}
    (he : Binary.Core.Encodes b.data.toList singleI32Const) :
    Convert.decompileBytes b = .ok singleI32Const_decompiled :=
  singleI32Const_decompileBytes_of_encodes he

example {bs : List UInt8}
    (henc : Binaryen.Exe.encodeModule? singleI32Const = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok singleI32Const_decompiled :=
  singleI32Const_decompileBytes_of_encoded henc

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.BytesTests
