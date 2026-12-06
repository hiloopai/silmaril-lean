module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeSectionThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeSectionTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) :=
  constI32_codeSection_eq b

end Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeSectionTests
