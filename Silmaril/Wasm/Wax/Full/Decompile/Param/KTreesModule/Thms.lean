module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesModule

/-! # The production module equation for the lowered `ktreesAst`-profile module

**The module equation** (`resolveToCore_ktreesLowered`). Production `resolveToCore`, that is
`Resolve.module_ {}` then `Bridge.toCoreModule`, takes the model `ktreesLowered fs`
(`KTreesResolve.Defs`) to exactly the Wasm module `ktreesMod fs`. It holds when there are at
most `2 ^ 32` functions and every call target exists (`KTree.callsBelow fs.length` for every
body). The proof follows every stage of the production resolver:
* sugar expansion and `declareRefs`, both the identity;
* the index spaces `[t_0, t_1]` and `[f_0, …]`;
* the explicit types;
* each function's type use, which resolves to its width's index after its inline signature is
  checked against that type;
* the body loop, resolving every tree with its direct calls;
* the export loop, which gives function `i` the index `i`;
* the empty table, memory, global, tag, element and data sections;
* Bridge's type, function and export conversion.

**Conditions, by stage.**
* **The resolver** needs every call target to exist. A call to a missing `$f_j` is an
  `unknown function` error (`KTreesResolve.resolve_fnSpace_ge`), so the equation is not
  unconditional.
* **Bridge** needs every function, call and export index below `2 ^ 32`. They are all below
  `fs.length`, so `fs.length ≤ 2 ^ 32` is enough. The pipeline's own bound, `fs.length < 2 ^ 32`,
  is `decompile_ktreesMod`'s.
* **Neither stage** checks that the callee has the caller's width (the other half of
  `callsOk`), or that export names are distinct. `resolveToCore_ktreesLowered_of_callsOk` states
  the equation under `callsOk`.

**The pipeline** (`pipeline_ktreesMod_of`). Production `RoundTrip.pipeline (ktreesMod fs)`
returns `ktreesMod fs`, under `decompile_ktreesMod`'s hypotheses and the lowering obligation
`Task.lowerKTrees fs`. It composes three steps:
* the source prefix `roundTrip_sourcePrefix_ktreesMod`: production decompile, render and
  `parseString`, `SameUpToLoc` to `ktreesAst fs`;
* `Task.lowerKTrees` on that freshly parsed AST, at the parser's own locations;
* the module equation.

**Not covered.** `Task.lowerKTrees` (that production lowering produces `ktreesLowered fs`) is an
explicit premise, not proved here. There is no validation theorem and no binary encoding. No
production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- **The module equation**: resolve, then Bridge, gives the original Wasm module. -/
theorem resolveToCore_ktreesLowered (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    resolveToCore (ktreesLowered fs) = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesModule.resolveToCore_ktrees fs hlen hc

/-- The module equation under `callsOk`. -/
theorem resolveToCore_ktreesLowered_of_callsOk (fs : List (String × KFn))
    (hlen : fs.length ≤ 2 ^ 32) (hcalls : callsOk fs = true) :
    resolveToCore (ktreesLowered fs) = .ok (ktreesMod fs) :=
  resolveToCore_ktreesLowered fs hlen
    (Proofs.Wasm.Wax.Full.Decompile.Param.KTreesModule.callsBelow_of_callsOk_fs fs hcalls)

/-- **The source prefix**: decompile, render, then parse. -/
theorem roundTrip_sourcePrefix_ktreesMod (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    ∃ p, RoundTrip.sourcePrefix (ktreesMod fs) = .ok p ∧ SameUpToLoc p (ktreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesModule.roundTrip_sourcePrefix_ktrees fs hlen hnd
    hcalls

/-- **The pipeline**, given the lowering obligation. -/
theorem pipeline_ktreesMod_of (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) (hL : Task.lowerKTrees fs) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesModule.pipeline_ktrees_of fs hlen hnd hcalls hL

end Silmaril.Wasm.Wax.Full.Decompile.Param
