module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeModuleParse

@[expose] public section

/-! # Production parse-back of the operator-tree module, and the conditional source prefix

**Token level, unconditional.** For every token array whose kinds are `treeKinds t e`, at any
locations, production `parseTokens` returns `treeAst t e` up to locations
(`parseTokens_treeKinds`, and its `SameUpToLoc` form). The proof composes three things:

* the precedence theorem for the body (`OpTreeParse`);
* field-level parser lemmas: the type line with unnamed parameters, the export attribute, and
  the header with named parameters;
* production `parseTokens` itself.

**Text level, conditional.** `Task.renderLexTree t e` states the open obligation: the production
renderer prints `treeAst t e`, and the production lexer reads that text as `treeKinds t e`.
Assuming it as an explicit hypothesis:

* `parseString_render_treeAst_of`: `parseString` of the rendered text is `treeAst t e` up to
  locations;
* `sourcePrefix_treeMod_of`: with the proved `decompile_treeMod`, the production source prefix
  `RoundTrip.sourcePrefix` (decompile, render, parse) of `treeMod t (e.code t)` is `treeAst t e`
  up to locations.

There are no other hypotheses: no size bound and no fuel side condition. Lowering, and a lexer or
renderer proof of `Task.renderLexTree`, are not covered.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Token-level module parse-back**, at any locations. -/
theorem parseTokens_treeKinds {ts : Array LToken} {t : Silmaril.Wasm.IntType} {e : OpTree}
    (h : ts.toList.map (·.tok) = treeKinds t e) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = treeAst t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.parseTokens_treeKinds h

/-- The same, with `SameUpToLoc`. -/
theorem parseTokens_treeKinds_sameUpToLoc {ts : Array LToken} {t : Silmaril.Wasm.IntType}
    {e : OpTree} (h : ts.toList.map (·.tok) = treeKinds t e) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (treeAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.parseTokens_treeKinds_sameUpToLoc h

/-- **Render, then parse**, given the open render/lex obligation. -/
theorem parseString_render_treeAst_of {t : Silmaril.Wasm.IntType} {e : OpTree}
    (hT : Task.renderLexTree t e) :
    ∃ s p, Render.render (treeAst t e) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = treeAst t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.parseString_render_of hT

/-- **The production source prefix** (decompile, render, parse) of every operator-tree module,
given the open render/lex obligation. -/
theorem sourcePrefix_treeMod_of (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hT : Task.renderLexTree t e) :
    (RoundTrip.sourcePrefix (treeMod t (e.code t))).map (relocModule Loc.dummy) =
      .ok (treeAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.sourcePrefix_of t e hT

end Silmaril.Wasm.Wax.Full.Decompile.Param
