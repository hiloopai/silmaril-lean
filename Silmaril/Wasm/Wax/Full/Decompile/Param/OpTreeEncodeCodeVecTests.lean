module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeVecThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeVecTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body := by
  obtain ⟨body, hbody, -⟩ := encCodeVec_tree_eq t e hsize
  exact ⟨body, hbody⟩

example (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encVec encCode (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) :=
  encCodeVec_tree_eq t e hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeVecTests
