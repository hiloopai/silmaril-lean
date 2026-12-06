module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstFixedSectionsThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeComposeThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstEncodeModule

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- The production `encodeModule?` bind chain for `constI32` reduces to its
fixed type, function and export sections followed by the exact code section. -/
theorem constI32_encodeModule_eq (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encodeModule? (constI32 b) =
        .ok (header ++ [1, 5, 1, 0x60, 0, 1, 0x7F] ++
          [3, 2, 1, 0] ++ [7, 7, 1, 3, 114, 117, 110, 0, 0] ++
          ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++
            ([0] ++ body)).length ++
            (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncodeModule.constI32_encodeModule_eq b

end Silmaril.Wasm.Wax.Full.Decompile.Param
