module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeModuleThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeModuleTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encodeModule? (constI32 b) =
        .ok (header ++ [1, 5, 1, 0x60, 0, 1, 0x7F] ++
          [3, 2, 1, 0] ++ [7, 7, 1, 3, 114, 117, 110, 0, 0] ++
          ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++
            ([0] ++ body)).length ++
            (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)))) :=
  constI32_encodeModule_eq b

end Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeModuleTests
