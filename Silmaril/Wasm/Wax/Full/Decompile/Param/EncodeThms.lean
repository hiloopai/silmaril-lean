module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeBase
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEncode

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

theorem encS_i32_length_le (b : BitVec 32) : (encS b.toInt).length ≤ 5 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.encS_i32_length_le b

end Silmaril.Wasm.Wax.Full.Decompile.Param
