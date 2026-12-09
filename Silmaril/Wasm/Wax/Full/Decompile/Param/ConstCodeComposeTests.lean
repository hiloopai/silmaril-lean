module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeComposeThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeComposeTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encVec encCode (constI32 b).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) :=
  constI32_codes_section_eq b

end Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeComposeTests
