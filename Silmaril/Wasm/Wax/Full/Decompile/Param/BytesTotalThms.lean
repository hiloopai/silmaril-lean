module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesThms
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBytesTotal

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constI32_valid (b : BitVec 32) : Validation.ModuleValid (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constI32_valid b

theorem constI32_withinLocalsLimit (b : BitVec 32) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constI32_withinLocalsLimit b

theorem constI32_input_ok (b : BitVec 32) :
    ∃ v, Input.ofModule (constI32 b) = .ok v :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constI32_input_ok b

theorem decompileBytes_constI32_of_decode_valid {b : BitVec 32} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI32 b)) :
    Convert.decompileBytes bytes = .ok (constAst b) :=
  decompileBytes_constI32_of_decode (constI32_valid b) hd

theorem decompileBytes_constI32_of_encodes_valid {b : BitVec 32} {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (constI32 b)) :
    Convert.decompileBytes bytes = .ok (constAst b) :=
  decompileBytes_constI32_of_encodes (constI32_valid b) (constI32_withinLocalsLimit b) he

theorem decompileBytes_constI32_of_encoded_valid {b : BitVec 32} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (constI32 b) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) :=
  decompileBytes_constI32_of_encoded (constI32_valid b)
    (constI32_withinLocalsLimit b) henc

end Silmaril.Wasm.Wax.Full.Decompile.Param
