module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeDecompileThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeDecompileTests

open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (b : BitVec 32) :
    ∃ bs, Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) :=
  constI32_encode_decompileBytes b

end Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeDecompileTests
