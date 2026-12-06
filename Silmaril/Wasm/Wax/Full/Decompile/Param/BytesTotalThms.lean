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

end Silmaril.Wasm.Wax.Full.Decompile.Param
