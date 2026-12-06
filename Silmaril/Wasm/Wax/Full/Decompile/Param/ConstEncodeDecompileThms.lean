module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeModuleThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstDecodeModuleThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesTotalThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstEncodeDecompile

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full.Decompile

/-- For every literal, the bytes are an actual successful production
`encodeModule?` result and `decompileBytes` returns the canonical AST. -/
theorem constI32_encode_decompileBytes (b : BitVec 32) :
    ∃ bs, Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncodeDecompile.constI32_encode_decompileBytes b

end Silmaril.Wasm.Wax.Full.Decompile.Param
