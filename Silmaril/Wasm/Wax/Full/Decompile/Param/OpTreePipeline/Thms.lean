module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreePipeline

@[expose] public section

/-! # The production pipeline returns every operator-tree module, from two explicit premises

`RoundTrip.pipeline` is the production chain: decompile, render, parse, lower, resolve, project.
For `treeMod t (e.code t)` it returns the module itself, assuming exactly two open premises:

* `Task.renderLexTree t e` (lexer lane): the renderer's text lexes as the modeled tokens;
* `Task.lowerTree t e` (lowering lane): every module equal to `treeAst t e` up to locations lowers
  to `treeLowered t e`.

Every other stage is proved unconditionally:

* decompile: `decompile_treeMod`;
* token-level parse-back: `parseTokens_treeKinds`;
* resolve and project: `resolveToCore_treeLowered`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The production pipeline is the identity on every operator-tree module**, given the render/lex
and lowering premises. -/
theorem pipeline_treeMod_of (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hT : Task.renderLexTree t e) (hL : Task.lowerTree t e) :
    RoundTrip.pipeline (treeMod t (e.code t)) = .ok (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.pipeline_of t e hT hL

end Silmaril.Wasm.Wax.Full.Decompile.Param
