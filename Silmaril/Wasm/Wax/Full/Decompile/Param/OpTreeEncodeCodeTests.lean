module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encCode (Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t)) =
        .ok (encU ([0] ++ body).length ++ ([0] ++ body)) :=
  encCode_tree_eq t e hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeTests
