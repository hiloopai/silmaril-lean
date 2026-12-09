module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Thms

@[expose] public section

/-! # The operator-tree pipeline, with the lowering premise as the only hypothesis

`pipeline_treeMod_of` (`OpTreePipeline.Thms`) assumes two open premises. One of them,
`Task.renderLexTree t e`, is now proved for every `t` and `e` by the lexer lane's
`LexInt.renderLexTree` (#8658). This corollary drops it.

The production pipeline returns `treeMod t (e.code t)` itself, assuming only
`Task.lowerTree t e`: every module equal to `treeAst t e` up to locations lowers, by production
`Lower.lowerModule`, to `treeLowered t e`.

* That premise is still required. It is not proved; it belongs to the lowering lane. The proof
  is blocked on production `Lower` being total on this path.
* The statement covers only the operator-tree family `treeMod t (e.code t)` (two integer
  parameters, integer binary operators), given as an abstract Wasm module.
* It makes no claim about bytes, other module families, or a general round trip.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The production pipeline is the identity on every operator-tree module**, given only the
lowering premise. -/
theorem pipeline_treeMod_of_lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    RoundTrip.pipeline (treeMod t (e.code t)) = .ok (treeMod t (e.code t)) :=
  pipeline_treeMod_of t e (LexInt.renderLexTree t e) hL

end Silmaril.Wasm.Wax.Full.Decompile.Param
