module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxRender

@[expose] public section

/-! # Exact production WAX rendering of nested `STree` expressions

Every constructor is covered by structural recursion on `STree`. The statement equation
preserves the renderer's outer parentheses for a block-headed binary expression; a bare `do`
or `if` does not receive them. The module is the canonical two-parameter `run` shell.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Production expression rendering at any indentation and precedence. -/
theorem render_stExpr (e : STree) (n p : Nat) :
    Render.expr n p e.wax = .ok (String.ofList (e.text n p)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.render_expr e n p

/-- Production rendering of the tree as one statement, including indentation and `;`. -/
theorem render_stStmt (e : STree) (n : Nat) :
    Render.stmts n [e.wax] = .ok (String.ofList (bIndent n ++ e.stmtText n ++ ";\n".toList)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.render_stmt e n

/-- The canonical `STree` module renders to `stModuleText`, with no depth or fuel premise. -/
theorem render_stModule (e : STree) :
    Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.render_module e

end Silmaril.Wasm.Wax.Full.Decompile.Param
