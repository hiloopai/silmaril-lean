module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncCodesThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncCodesTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encVec encCode (constI32 b).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) :=
  constI32_encCodes_eq b

end Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncCodesTests
