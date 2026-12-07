module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms

/-! # Compile-back of `ktreesMod fs`, with body elaboration as the explicit premise

This composes the lowering proofs (`lowerKTrees_of_elabsTo`) with the module equation and the
source prefix (`KTreesModule`). The result is production compile-back of the multi-function,
mixed-width profile with direct calls. Every premise is explicit:
* `hlen`: the function count fits a Wasm index;
* `hnd`: export names are distinct;
* `hcalls`: `callsOk fs`, so every call names an existing function of the caller's width;
* `hd`: every tree satisfies `depth + 2 ≤ Lower.dispatchFuel`. This is a sufficient lowering
  fuel bound. Production fuel does bound the depth, so this premise cannot be dropped;
* `hE : KTreesElabsTo fs`: the body-elaboration premise, which is **not discharged here**.

The statements:
* `lowerKTrees_of_ktreesElabsTo`: `Task.lowerKTrees fs`.
* `compileCore_ktreesAst_of`: production `RoundTrip.compileCore` (`Lower.lowerModule`, then
  `Resolve.module_ {}`, then `Bridge.toCoreModule`) sends every `p` relocation-equal to
  `ktreesAst fs` to `ktreesMod fs`.
* `pipeline_ktreesMod_of_elabsTo`: production `RoundTrip.pipeline` (decompile, render, parse,
  then `compileCore`) returns `ktreesMod fs` on `ktreesMod fs`.

**Not covered.** Discharging `KTreesElabsTo`, Wasm validation, and binary encoding. No
production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `Task.lowerKTrees fs` from the elaboration premise and the fuel bound. -/
theorem lowerKTrees_of_ktreesElabsTo (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hd : ∀ p ∈ fs, p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    (hE : KTreesElabsTo fs) : Task.lowerKTrees fs :=
  lowerKTrees_of_elabsTo fs hnd hd hE

/-- **Compile-back of any parse of the profile.** -/
theorem compileCore_ktreesAst_of (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.depth + 2 ≤ Lower.dispatchFuel) (hE : KTreesElabsTo fs)
    (p : Module Loc) (hp : SameUpToLoc p (ktreesAst fs)) :
    RoundTrip.compileCore p = .ok (ktreesMod fs) := by
  rw [compileCore_eq, lowerKTrees_of_ktreesElabsTo fs hnd hd hE p hp]
  exact resolveToCore_ktreesLowered_of_callsOk fs hlen hcalls

/-- **The production pipeline on `ktreesMod fs`**, with body elaboration as the premise. -/
theorem pipeline_ktreesMod_of_elabsTo (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.depth + 2 ≤ Lower.dispatchFuel) (hE : KTreesElabsTo fs) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  pipeline_ktreesMod_of fs hlen hnd hcalls (lowerKTrees_of_ktreesElabsTo fs hnd hd hE)

end Silmaril.Wasm.Wax.Full.Decompile.Param
