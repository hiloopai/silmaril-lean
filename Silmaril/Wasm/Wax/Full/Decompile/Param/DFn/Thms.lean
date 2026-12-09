module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDFn

@[expose] public section

/-! # Source prefix (decompile, render, parse) on the declared-local subprofile

For every `DFn` `f` (`DFn.Defs`), the module `dMod f` goes through three production stages:
1. production `Convert.decompile` returns the expected AST `xtreesAstL [("run", f.toX)]`
   (`decompile_d`);
2. production `Render.render` prints it;
3. production `parseString` reads the text back to a module `SameUpToLoc` that AST
   (`sourcePrefix_d`, and `roundTrip_sourcePrefix_d` through `RoundTrip.sourcePrefix`).

`ast_d` shows the AST is the two-parameter `run` module whose body is `dStmts f`: the
declarations, the writes, then the result read.

**Hypotheses.** None beyond what `DFn` fixes:
* the integer type `t`, shared by all locals;
* write and read indices below `2 + nl`;
* `2 + nl < 2 ^ 32`;
* `readAfterWrite`: a result read of a declared local follows a write to it, so the profile
  never relies on Wasm's zero default. The structural claims here do not use this field.

**Reuse.** The proof composes existing facts, read-only:
* render: `render_gstmt` for writes, and `render_boundModule` for the module shell;
* lex: `seg_gstmt`, `gtext_*` and the lexer segments, and the shared `lex_boundStmtModule`;
* parse: `frun_bstmt` for writes, `statement_let_decl` and `stmtSeq_cons` for declarations,
  `frun_expr_ident` and `statement_ident` for the read, and `parseTokens_boundBody`.

It adds the render, lex and cursor steps for the declaration and the read. The parser lane is
not edited.

**Not claimed.** A successful parse-back is not WAX elaboration, lowering or compilation, and
this is not a semantic claim. `OpTree` leaves are still parameters only, so a declared local can
be written and read as the result, but not read inside a tree. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production decompile** of a declared-local function. -/
theorem decompile_d (f : DFn) :
    Convert.decompile (dMod f) = .ok (xtreesAstL [("run", f.toX)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.decompile_d f

/-- **The decompiled AST is the two-parameter `run` module over `dStmts f`.** -/
theorem ast_d (f : DFn) :
    xtreesAstL [("run", f.toX)] = boundModuleAst f.t ((dStmts f).map (DStmt.wax f.t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.ast_d f

/-- **Decompile, render, parse**: production's three stages, ending `SameUpToLoc` the decompiled
AST. -/
theorem sourcePrefix_d (f : DFn) :
    ∃ str p, Convert.decompile (dMod f) = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (xtreesAstL [("run", f.toX)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.sourcePrefix_d f

/-- **The same through production's `RoundTrip.sourcePrefix`.** -/
theorem roundTrip_sourcePrefix_d (f : DFn) :
    ∃ p, RoundTrip.sourcePrefix (dMod f) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", f.toX)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.roundTrip_sourcePrefix_d f

/-! ## Kernel-checked representative -/

/-- `run(x_0: i32, x_1: i32) -> i32 { let x_2: i32; x_2 = x_0 + x_1; x_2; }`: one declared
local, written from the parameters and then read as the result. -/
def dRep : DFn where
  t := .i32
  nl := 1
  ws := [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1))]
  r := ⟨2, by decide⟩
  bounded := by decide
  readAfterWrite := Or.inr (by simp)

/-- **Kernel-checked representative.**
* Production decompile gives the `run` module whose body is exactly the statements
  `let x_2: i32;`, then `x_2 = x_0 + x_1;`, then `x_2;`.
* Production `RoundTrip.sourcePrefix` reads the rendered text back `SameUpToLoc` that AST. -/
theorem dRep_sourcePrefix :
    Convert.decompile (dMod dRep) =
      .ok (boundModuleAst .i32
        [(DStmt.decl 2).wax .i32, (DStmt.set 2 (.bin .add (.param 0) (.param 1))).wax .i32,
         (DStmt.read 2).wax .i32]) ∧
    ∃ p, RoundTrip.sourcePrefix (dMod dRep) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", dRep.toX)]) :=
  ⟨(decompile_d dRep).trans (by rw [ast_d]; rfl), roundTrip_sourcePrefix_d dRep⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
