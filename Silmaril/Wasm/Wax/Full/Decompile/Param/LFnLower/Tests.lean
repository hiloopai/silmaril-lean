module

import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Thms

/-! # `LFn` lowering: the source lane's kernel-checked representative through the pipeline

`lRep` (#9423) is
`run(x_0: i64, x_1: i64) -> i64 { let x_2: i64; x_2 = x_0 + x_1; x_2 * x_2 - x_0; }`.
It has a declared local that is written from the parameters, then read twice inside the result tree.
Every premise of `pipeline_l` is discharged here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLowerTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

example : RoundTrip.pipeline (lMod lRep) = .ok (lMod lRep) :=
  pipeline_l lRep
    (by intro w hw; cases hw with
        | head => simp [LTree.NoRot]
        | tail _ h => cases h)
    (by intro w hw; cases hw with
        | head => simp [LTree.depth]
        | tail _ h => cases h)
    (by simp [lRep, LTree.NoRot]) (by simp [lRep, LTree.depth])

end Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLowerTests
