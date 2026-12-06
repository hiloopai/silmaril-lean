module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ModuleThms
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip.Bytes

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm.Wax.Full.Decompile

theorem singleI32Const_withinLocalsLimit :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit singleI32Const :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_withinLocalsLimit

theorem singleI32Const_decompileBytes_of_decode {b : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok singleI32Const) :
    Convert.decompileBytes b = .ok singleI32Const_decompiled :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_decompileBytes_of_decode hd

theorem singleI32Const_decompileBytes_of_encodes {b : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes b.data.toList singleI32Const) :
    Convert.decompileBytes b = .ok singleI32Const_decompiled :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_decompileBytes_of_encodes he

theorem singleI32Const_decompileBytes_of_encoded {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? singleI32Const = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok singleI32Const_decompiled :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_decompileBytes_of_encoded henc

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
