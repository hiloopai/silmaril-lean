module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSectionThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSectionTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 := by
  obtain ⟨body, hbody, hlen, -⟩ := encCodeSection_tree_eq t e hsize
  exact ⟨body, hbody, hlen⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSectionTests
