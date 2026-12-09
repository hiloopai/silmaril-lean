module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeGrammarThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeGrammarTests

open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binary.Core.Decode
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example : encLocals ([] : List Silmaril.Wasm.ValType) = .ok [0] := encLocals_empty_ok

example (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧ body.length ≤ instrBound e + 1 ∧
      Code Forms.all (encU ([0] ++ body).length ++ ([0] ++ body))
        ([], e.code t) := by
  obtain ⟨body, hbody, hlen, -, hgrammar, -⟩ := encCode_tree_readback t e hsize
  exact ⟨body, hbody, hlen, hgrammar⟩

example (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, ReadsBack readCode (encU ([0] ++ body).length ++ ([0] ++ body))
      ([], e.code t) := by
  obtain ⟨body, -, -, -, -, hread⟩ := encCode_tree_readback t e hsize
  exact ⟨body, hread⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeGrammarTests
