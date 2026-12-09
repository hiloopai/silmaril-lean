module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms

/-! # Compile-back of `ktreesMod fs`, with body elaboration as the explicit premise

The `_total` statements compose production lowering with the module equations in
`KTreesModule`. They require `KTreesElabsTo fs` and distinct export names at any tree
depth. Compile-back and the pipeline also require `callsOk fs` and the corresponding
function count bound. The earlier statements retain their depth arguments for compatibility.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Production lowering of the profile from the elaboration premise. -/
theorem lowerKTrees_of_ktreesElabsTo_total (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hE : KTreesElabsTo fs) : Task.lowerKTrees fs :=
  lowerKTrees_of_elabsTo_total fs hnd hE

/-- Production compile-back of any module equal to the profile up to locations. -/
theorem compileCore_ktreesAst_of_total (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) (hE : KTreesElabsTo fs)
    (p : Module Loc) (hp : SameUpToLoc p (ktreesAst fs)) :
    RoundTrip.compileCore p = .ok (ktreesMod fs) := by
  rw [compileCore_eq, lowerKTrees_of_ktreesElabsTo_total fs hnd hE p hp]
  exact resolveToCore_ktreesLowered_of_callsOk fs hlen hcalls

/-- The production pipeline fixes the module given body elaboration. -/
theorem pipeline_ktreesMod_of_elabsTo_total (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) (hE : KTreesElabsTo fs) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  pipeline_ktreesMod_of fs hlen hnd hcalls (lowerKTrees_of_ktreesElabsTo_total fs hnd hE)

/-! ## Compatibility with the bounded statements -/

theorem lowerKTrees_of_ktreesElabsTo (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hd : ∀ p ∈ fs, p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    (hE : KTreesElabsTo fs) : Task.lowerKTrees fs :=
  let _ := hd
  lowerKTrees_of_ktreesElabsTo_total fs hnd hE

theorem compileCore_ktreesAst_of (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.depth + 2 ≤ Lower.dispatchFuel) (hE : KTreesElabsTo fs)
    (p : Module Loc) (hp : SameUpToLoc p (ktreesAst fs)) :
    RoundTrip.compileCore p = .ok (ktreesMod fs) :=
  let _ := hd
  compileCore_ktreesAst_of_total fs hlen hnd hcalls hE p hp

theorem pipeline_ktreesMod_of_elabsTo (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.depth + 2 ≤ Lower.dispatchFuel) (hE : KTreesElabsTo fs) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  let _ := hd
  pipeline_ktreesMod_of_elabsTo_total fs hlen hnd hcalls hE

end Silmaril.Wasm.Wax.Full.Decompile.Param
