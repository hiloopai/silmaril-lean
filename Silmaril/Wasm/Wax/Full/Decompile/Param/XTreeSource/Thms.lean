module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreeSource

@[expose] public section

/-! # Source prefix (decompile, render, parse) on the parameter-write subprofile of `XTrees`

For every integer type `t`, every list `ws` of parameter writes `(k, a)` (`k : Fin 2`, `a` an
`OpTree`) and every `OpTree` value `e`, the module `pwMod t ws e` goes through three production
stages:
1. production `Convert.decompile` returns the expected AST `xtreesAstL [("run", pwFn t ws e)]`
   (`decompile_xtreesModL`);
2. production `Render.render` prints that AST;
3. production `parseString` reads the text back to a module `SameUpToLoc` that AST
   (`sourcePrefix_pw`, and `roundTrip_sourcePrefix_pw` through production's
   `RoundTrip.sourcePrefix`).

**Hypotheses.** None beyond the subprofile's shape, which `pwMod` fixes by definition:
* the single function is named `"run"`;
* its type is `(t, t) → t` with no declared locals;
* each write's index is `k < 2`, a parameter;
* trees use only parameters and integer binary operators at `t`.

The proof composes the decompiler theorem with the parse lane's `parseString_render_gstmts`.
`ast_pw` is the bridge between them: the decompiler's expected AST is the parse lane's
`boundModuleAst t ((pwStmts ws e).map …)`, and it holds by definitional unfolding.

**Not claimed.**
* Arbitrary `XTrees` modules are not covered: declared locals (`let x_k: T;`), literals, `tee`,
  calls, conversions and the other nodes are outside this subprofile.
* Wasm reconstruction is not claimed: lowering, resolution and the Core projection are not
  covered.
* Semantic equivalence is not claimed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The decompiler's expected AST is the parse lane's bound-module AST.** -/
theorem ast_pw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    xtreesAstL [("run", pwFn t ws e)] =
      boundModuleAst t ((pwStmts ws e).map fun s => (s.toB).wax t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeSourceP.ast_pw t ws e

/-- **Production decompile** of the subprofile, with no hypotheses. -/
theorem decompile_pw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Convert.decompile (pwMod t ws e) = .ok (xtreesAstL [("run", pwFn t ws e)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeSourceP.decompile_pw t ws e

/-- **Decompile, render, parse**: production's three stages, ending `SameUpToLoc` the decompiled
AST. -/
theorem sourcePrefix_pw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ str p, Convert.decompile (pwMod t ws e) = .ok (xtreesAstL [("run", pwFn t ws e)]) ∧
      Render.render (xtreesAstL [("run", pwFn t ws e)]) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (xtreesAstL [("run", pwFn t ws e)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeSourceP.sourcePrefix_pw t ws e

/-- **The same through production's `RoundTrip.sourcePrefix`.** -/
theorem roundTrip_sourcePrefix_pw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree))
    (e : OpTree) :
    ∃ p, RoundTrip.sourcePrefix (pwMod t ws e) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", pwFn t ws e)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeSourceP.roundTrip_sourcePrefix_pw t ws e

/-! ## Kernel-checked representative -/

/-- The write `x_0 = x_0 + x_1`. -/
def pwRepWrites : List (Fin 2 × OpTree) := [(0, .bin .add (.param 0) (.param 1))]

/-- The value `x_0`. -/
def pwRepValue : OpTree := .param 0

/-- **Kernel-checked representative**: `run(x_0: i32, x_1: i32) -> i32 { x_0 = x_0 + x_1; x_0; }`.
Production decompile gives the expected AST, which is the parse lane's bound-module AST for the
statements `x_0 = x_0 + x_1; x_0;`. Production `RoundTrip.sourcePrefix` reads the rendered text
back `SameUpToLoc` that AST. (`XTreeSource.Tests` checks the exact rendered text by evaluation.) -/
theorem pwRep_sourcePrefix :
    Convert.decompile (pwMod .i32 pwRepWrites pwRepValue) =
      .ok (boundModuleAst .i32
        [(GStmt.setTree 0 (.bin .add (.param 0) (.param 1))).toB.wax .i32,
         (GStmt.tree (.param 0)).toB.wax .i32]) ∧
    ∃ p, RoundTrip.sourcePrefix (pwMod .i32 pwRepWrites pwRepValue) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", pwFn .i32 pwRepWrites pwRepValue)]) :=
  ⟨(decompile_pw .i32 pwRepWrites pwRepValue).trans (by rw [ast_pw]; rfl),
   roundTrip_sourcePrefix_pw .i32 pwRepWrites pwRepValue⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
