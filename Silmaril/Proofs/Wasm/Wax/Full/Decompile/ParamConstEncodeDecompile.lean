module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeModuleThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstDecodeModuleThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesTotalThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncodeDecompile

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constI32_encode_decompileBytes (b : BitVec 32) :
    ∃ bs, encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) := by
  obtain ⟨body, hbody, henc⟩ := constI32_encodeModule_eq b
  exact ⟨_, henc, decompileBytes_constI32_of_encoded_valid henc⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncodeDecompile
