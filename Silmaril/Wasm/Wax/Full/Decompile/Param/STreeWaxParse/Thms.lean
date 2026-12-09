module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxParse

@[expose] public section

/-! # Production WAX read-back of nested `STree` source

The parser consumes `STree.kinds` at expression boundaries and `STree.stmtKinds` at statement
boundaries. The latter retains the renderer's parentheses around block-headed operators.
The cursor proof descends on the tree's node count, including the condition and both arms of an
`if`. The statement budget is bounded by token count, so the production module parser's own
budget suffices at every depth. Parsed ASTs are compared after erasing source locations.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Every structured tree supplies the render, lex and cursor contract of a body statement. -/
theorem stmtRT_st (e : STree) : FnBodyRoundTrip.StmtRT (stStmt e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.stmtRT e

/-- Production token read-back of the canonical module, independently of token locations. -/
theorem parseTokens_stModule (e : STree) {ts : Array LToken}
    (h : ts.toList.map (·.tok) = boundModKinds .i32 (e.stmtKinds ++ [.semi])) :
    ∃ m, parseTokens ts = .ok m ∧ relocModule Loc.dummy m = boundModuleAst .i32 [e.wax] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.parseTokens e h

/-- Exact production rendering and `parseString` read-back of every structured source tree. -/
theorem parseString_render_stModule (e : STree) :
    ∃ m, Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) ∧
      parseString (stModuleText e) = .ok m ∧
      relocModule Loc.dummy m = boundModuleAst .i32 [e.wax] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.parseString_render e

/-- Production decompile, render and parse return the canonical AST up to locations. -/
theorem sourcePrefix_stTree (e : STree) :
    (RoundTrip.sourcePrefix (treeMod .i32 (stCode e))).map (relocModule Loc.dummy) =
      .ok (boundModuleAst .i32 [e.wax]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.sourcePrefix e

end Silmaril.Wasm.Wax.Full.Decompile.Param
