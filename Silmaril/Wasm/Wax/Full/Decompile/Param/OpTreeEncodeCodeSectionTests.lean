module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSectionThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSectionTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encVec encCode (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 := by
  obtain ⟨body, hbody, hcode, hlen, -⟩ := encCodeSection_tree_eq t e hsize
  exact ⟨body, hbody, hcode, hlen⟩

example (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) := by
  obtain ⟨body, hbody, -, -, hsection⟩ := encCodeSection_tree_eq t e hsize
  exact ⟨body, hbody, hsection⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSectionTests
