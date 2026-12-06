module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBytes

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full.Decompile

theorem decompileBytes_constI32_of_decode {b : BitVec 32} {bytes : ByteArray}
    (hv : Validation.ModuleValid (constI32 b))
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI32 b)) :
    Convert.decompileBytes bytes = .ok (constAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompileBytes_constI32_of_decode hv hd

theorem decompileBytes_constI32_of_encodes {b : BitVec 32} {bytes : ByteArray}
    (hv : Validation.ModuleValid (constI32 b))
    (hmax : Silmaril.Wasm.Binary.Core.WithinLocalsLimit (constI32 b))
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (constI32 b)) :
    Convert.decompileBytes bytes = .ok (constAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompileBytes_constI32_of_encodes hv hmax he

theorem decompileBytes_constI32_of_encoded {b : BitVec 32} {bs : List UInt8}
    (hv : Validation.ModuleValid (constI32 b))
    (hmax : Silmaril.Wasm.Binary.Core.WithinLocalsLimit (constI32 b))
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (constI32 b) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompileBytes_constI32_of_encoded hv hmax henc

end Silmaril.Wasm.Wax.Full.Decompile.Param
