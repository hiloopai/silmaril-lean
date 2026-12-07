module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerFunc

/-! # The per-function lowering premise, split into elaboration and typed-body lowering

`KFnLowers` (`KTreesLowerPasses.Defs`) is the per-function premise of the lowering driver
(`lowerModule_ktreesAstAt_of`). Here it is reduced to two independent results by proving the
`lowerFuncWith` step:

* **elaboration** (`hel`): production `Elab.run` of `elabFuncWith` on function `i`'s located body,
  in the driver's environment without globals and its configuration, returns `(typed, store)`.
  This is 447394cd's direct-call elaboration lane;
* **typed-body lowering** (`hcode`, `hcs`, `hst`): production `typed.mapM lowerWith`, from the
  production entry state `Fragment.lowerEntry` over the two parameters, returns code that
  flattens to the tree's lowered text code `c.tcode`, with no allocated local.

`kFnLowers_of` is that reduction. `lowerFuncWith_kfnAt` is the step itself: with the identity
remap, production `lowerFuncWith` on the located field gives exactly `kfnLowered i ⟨t, c⟩ name`.
It decodes the export attribute (`exports_kfnAt`) and finds no compilation priority. The
driver's remap is the identity (`remap_kFieldCtxAt`).

**Not covered.** Neither half is discharged. The elaboration depth bound (`Elab.dispatchFuel`)
and the lowering one (`Lower.dispatchFuel`) belong to those halves: the useful form is a
sufficient explicit bound from the checked recursion. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The driver's remap is the identity. -/
theorem remap_kFieldCtxAt (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)
    (n : String) : (kFieldCtxAt fs T0 T1 Ls).info.remap n = n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerFunc.remap_kFieldCtxAt fs T0 T1 Ls n

/-- **`KFnLowers` from elaboration and typed-body lowering.** -/
theorem kFnLowers_of (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat)
    (t : Silmaril.Wasm.IntType) (c : KTree t) (name : String) (L : KFnLocs)
    (hremap : ∀ n, C.info.remap n = n) (typed : List TypedInstr) (store : Elab.Store)
    (cs : List (List Target.TInstr)) (st : Lower.LState)
    (hel : Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t))]
        [Convert.numType (.int t)] L.body L.field none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith C.lanes)).run
      ⟨store, { C.info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none
        [⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)), L.p0⟩,
         ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t)), L.p1⟩]) = .ok (cs, st))
    (hcs : cs.flatten = c.tcode) (hst : st.allocated = []) :
    KFnLowers C E i ⟨t, c⟩ name L :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerFunc.kFnLowers_of C E i t c name L hremap typed
    store cs st hel hcode hcs hst

end Silmaril.Wasm.Wax.Full.Decompile.Param
