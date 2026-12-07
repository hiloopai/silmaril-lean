module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeDriver.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFn

@[expose] public section

/-! # Declared locals read as operands: decompile and the AST

* `decompile_l`: production `Convert.decompile` of `lMod f` returns exactly the `XTrees` AST of
  `f.toX`, for every `LFn`, with no hypothesis beyond the profile.
* `ast_l`: that AST is the two-parameter `run` module (`boundModuleAst`) whose body is
  `lStmts f`: the declarations `let x_k: T;`, the writes `x_k = a;`, then the value `e`.

* `ast_l_dlBody`: the same AST is the declared-local driver seam's parametric body
  `dlBody t nl ws e` (`LTreeDriver.Defs`, #9386), with the writes' targets as `Nat`
  (`f.ws.map fun w => (w.1.val, w.2)`). This is the match the driver seam asks a profile for.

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

/-- **The driver-seam handoff**: the AST is `boundModuleAst t (dlBody t nl ws e)`. -/
theorem ast_l_dlBody (f : LFn) :
    xtreesAstL [("run", f.toX)] =
      boundModuleAst f.t (dlBody f.t f.nl (f.ws.map fun w => (w.1.val, w.2)) f.e) := by
  rw [ast_l, Proofs.Wasm.Wax.Full.Decompile.Param.LFnP.lStmts_dlBody]

end Silmaril.Wasm.Wax.Full.Decompile.Param
