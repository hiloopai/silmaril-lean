module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFn

@[expose] public section

/-! # Declared locals read as operands: decompile and the AST

* `decompile_l`: production `Convert.decompile` of `lMod f` returns exactly the `XTrees` AST of
  `f.toX`, for every `LFn`, with no hypothesis beyond the profile.
* `ast_l`: that AST is the two-parameter `run` module (`boundModuleAst`) whose body is
  `lStmts f`: the declarations `let x_k: T;`, the writes `x_k = a;`, then the value `e`.

These are decompile claims only. Render, lex and parse of the body are the next step; the
expression steps are `LexInt.render_ltree`, `LexInt.seg_ltree` and `expr_ltree_kinds`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production decompile** of the `LFn` module. -/
theorem decompile_l (f : LFn) :
    Convert.decompile (lMod f) = .ok (xtreesAstL [("run", f.toX)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LFnP.decompile_l f

/-- The AST is the two-parameter `run` module over the body statements `lStmts f`. -/
theorem ast_l (f : LFn) :
    xtreesAstL [("run", f.toX)] = boundModuleAst f.t ((lStmts f).map (LStmt.wax f.t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LFnP.ast_l f

end Silmaril.Wasm.Wax.Full.Decompile.Param
