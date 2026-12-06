module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeComposeThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEncodeModule

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

theorem constI32_encCode_ok (b : BitVec 32) :
    ∃ bs, encCode (Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b]) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constI32_encCode_ok b

end Silmaril.Wasm.Wax.Full.Decompile.Param
