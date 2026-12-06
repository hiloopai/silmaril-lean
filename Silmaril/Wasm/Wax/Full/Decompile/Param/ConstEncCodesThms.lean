module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstEncCodes

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- Production `encVec encCode` constructs the exact symbolic singleton code
payload for every `constI32` literal. -/
theorem constI32_encCodes_eq (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encVec encCode (constI32 b).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncCodes.constI32_encCodes_eq b

end Silmaril.Wasm.Wax.Full.Decompile.Param
