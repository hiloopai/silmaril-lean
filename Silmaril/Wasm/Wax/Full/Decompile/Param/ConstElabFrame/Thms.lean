module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstElabFrame.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstElabFrame

/-! # The elaboration frame of a function `() → i32`: setup and final result check

The production `Elab.elabFuncWith cfg [] [.i32] [i] lf none`, for any config, environment,
function location `lf` and single body instruction `i`, around the body's sequence:

* `elabFuncWith_i32_setup`: setup. For any body, `Elab.run` is the body continuation
  `elabFuncWithBody … #[0]` run from `constElabSetupState`, which has return cell `0` at `i32`.
  The scope's restoration does not touch the store.
* `elabFuncWithBody_i32_single`: the finish. Suppose the sequence of `[i]`, run from
  `constElabSeqState` (the setup state with the function's label frame), returns:
  * one typed node `j` on cell `1`, with stack `#[1]`, reachable;
  * a state whose store is `constNumberStore` (cell `1` a `.number` root) and whose label stack
    is that frame.

  Then the continuation pops the frame and does not retag `j`: `j` has a cell, so it is not a
  divergent inferred block. The final `checkValues` settles cell `1` to `i32`, by the merged
  `CTreeLower.checkValues_number_to_i32`. The store is `constI32Store`.
* `elabFuncWith_i32_single`: the two composed. `Elab.run` returns `([j], constI32Store)`.
* `valType_constI32Store`: under `constI32Store`, a node on cell `1` has value type `i32`.
* `constElabSeqState_store_push`: appending a `.number` root to the sequence state's store gives
  `constNumberStore`. This is the shape a singleton number dispatch leaves.

The sequence hypothesis `hseq` and its post-state facts are the singleton dispatch, owned by
the elaboration lane. Nothing here depends on the literal's sign or on the lowering driver.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem elabFuncWith_i32_setup (cfg : Config) (env : ModuleEnv) (body : List (Instr Loc))
    (lf : Loc) :
    Elab.run env (elabFuncWith cfg [] [.i32] body lf none) =
      (((elabFuncWithBody cfg [.i32] body lf none #[0]).run env).run constElabSetupState).map
        fun (a, s) => (a, s.store) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.elabFuncWith_i32_setup cfg env body lf

theorem elabFuncWithBody_i32_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run
      constElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = constNumberStore)
    (hl : s2.labels = constElabSeqState.labels) :
    ((elabFuncWithBody cfg [.i32] [i] lf none #[0]).run env).run constElabSetupState =
      .ok ([j], { s2 with labels := [], locals := [], store := constI32Store }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.elabFuncWithBody_i32_single cfg env lf i j s2 hseq hj hs hl

theorem elabFuncWith_i32_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run
      constElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = constNumberStore)
    (hl : s2.labels = constElabSeqState.labels) :
    Elab.run env (elabFuncWith cfg [] [.i32] [i] lf none) = .ok ([j], constI32Store) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.elabFuncWith_i32_single cfg env lf i j s2 hseq hj hs hl

theorem valType_constI32Store (info : TypeInfo) (i : TypedInstr) (hi : i.info.cells = #[1]) :
    Typing.valType? ⟨constI32Store, info⟩ i = some .i32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.valType_constI32Store info i hi

theorem constElabSeqState_store_push :
    ({ constElabSeqState.store with
        nodes := constElabSeqState.store.nodes.push (Node.root InferredType.number) } : Store) =
      constNumberStore :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constElabSeqState_store_push

end Silmaril.Wasm.Wax.Full.Decompile.Param
