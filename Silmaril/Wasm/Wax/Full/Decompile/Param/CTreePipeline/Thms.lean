module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreePipeline

@[expose] public section

/-! # The production pipeline returns every constant-tree module, from two explicit premises

`RoundTrip.pipeline` is the production chain: decompile, render, parse, lower, resolve, project.
For `treeMod t c.code`, it returns the module itself, for both widths and every constant tree,
assuming exactly two open premises:

* `Task.parseCTree t c` (parser lane, `CTreePipeline.Defs`): token arrays with the kinds of the
  rendered module parse to `ctreeAst t c` up to locations;
* `Task.lowerCTree t c` (lowering lane, `CTreeLower.Defs`): every module equal to `ctreeAst t c`
  up to locations lowers to `ctreeLowered t c`.

Both premises are open. This is not a verified round trip until they are discharged. The other
stages are proved unconditionally:

* decompile: `decompile_ctreeMod`;
* render, then lex: `LexInt.renderLex_ctree` (#8693);
* resolve and project: `resolveToCore_ctreeLowered`.

`parseCTree_toC` proves that the parse premise holds on the constant-free trees, from the
established `parseTokens_treeKinds_sameUpToLoc`. The scope is this module family as abstract
Wasm modules. There is no claim about bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The production source prefix** (decompile, render, parse) of every constant-tree module,
given the parse premise. -/
theorem sourcePrefix_ctreeMod_of (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) :
    ∃ p, RoundTrip.sourcePrefix (treeMod t c.code) = .ok p ∧ SameUpToLoc p (ctreeAst t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreePipeline.sourcePrefix_of t c hP

/-- **The production pipeline returns every constant-tree module**, given the parse and lowering
premises. -/
theorem pipeline_ctreeMod_of (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) (hL : Task.lowerCTree t c) :
    RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreePipeline.pipeline_of t c hP hL

/-- On the constant-free trees, the parse premise is the established operator-tree parse-back. -/
theorem parseCTree_toC (t : Silmaril.Wasm.IntType) (e : OpTree) : Task.parseCTree t e.toC := by
  intro ts h
  rw [LexInt.ctreeModKinds_toC] at h
  rw [ast_toC]; exact parseTokens_treeKinds_sameUpToLoc h

end Silmaril.Wasm.Wax.Full.Decompile.Param
