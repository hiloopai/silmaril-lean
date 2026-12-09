module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnSource

@[expose] public section

/-! # Source prefix (decompile, render, parse) on the `LFn` profile

For every `LFn` `f` (`LFn.Defs`), the module `lMod f` goes through three production stages:
1. production `Convert.decompile` returns the expected AST `xtreesAstL [("run", f.toX)]`
   (`decompile_l`, `LFn.Thms`);
2. production `Render.render` prints it;
3. production `parseString` reads the text back to a module `SameUpToLoc` that AST
   (`sourcePrefix_l`, and `roundTrip_sourcePrefix_l` through `RoundTrip.sourcePrefix`).

The AST's body is `lStmts f` (`ast_l`): the declarations `let x_k: T`, the writes `x_k = a`, then
the value statement `e`. Unlike `DFn`, every tree's leaves range over the parameters **and** the
declared locals (`LTree (2 + nl)`), so a declared local can be read inside a write's tree and
inside the result tree.

**Hypotheses.** None beyond what `LFn` fixes: one integer type `t` for all locals, indices below
`2 + nl`, and `2 + nl < 2 ^ 32`. There is no read-before-write premise: this is a structural
claim about text, and it holds whether or not a local is read before it is written.

**Reuse.** The proof composes existing facts, read-only:
* trees: `render_ltree`, `seg_ltree`, `ltext_head` (`LexInt.LTree`) and `frun_expr_tree`
  (`LTreeParse`);
* declarations: the `DFn` render and lex steps, and `statement_let_decl`;
* writes: `statement_set` and the lexer segments; the shared `lex_boundStmtModule`,
  `stmtSeq_cons`, `parseTokens_boundBody` and `render_boundModule`.

It adds the statement-level cursor for a tree (`statement` dispatches a tree that starts with
an identifier or `(` to the plain-statement path) and the per-statement steps. No parser,
lexer, renderer or other lane's file is edited.

**Not claimed.** A successful parse-back is not WAX elaboration, lowering or compilation, and
this is not a semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A tree printed at precedence at most 2 lexes to its level-0 kinds. -/
theorem LTree.kinds_low {n : Nat} (e : LTree n) {p : Nat} (hp : p ≤ 2) :
    e.kinds p = e.kinds 0 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LFnSourceP.kinds_lowL e p hp

/-- **Decompile, render, parse**: production's three stages, ending `SameUpToLoc` the decompiled
AST. -/
theorem sourcePrefix_l (f : LFn) :
    ∃ str p, Convert.decompile (lMod f) = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (xtreesAstL [("run", f.toX)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LFnSourceP.sourcePrefix_l f

/-- **The same through production's `RoundTrip.sourcePrefix`.** -/
theorem roundTrip_sourcePrefix_l (f : LFn) :
    ∃ p, RoundTrip.sourcePrefix (lMod f) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", f.toX)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LFnSourceP.roundTrip_sourcePrefix_l f

/-! ## Kernel-checked representative -/

/-- `run(x_0: i64, x_1: i64) -> i64 { let x_2: i64; x_2 = x_0 + x_1; x_2 * x_2 - x_0; }`: a
declared local written from the parameters, then read twice inside the result tree. -/
def lRep : LFn where
  t := .i64
  nl := 1
  ws := [(⟨2, by decide⟩, .bin .add (.local ⟨0, by decide⟩) (.local ⟨1, by decide⟩))]
  e := .bin .sub (.bin .mul (.local ⟨2, by decide⟩) (.local ⟨2, by decide⟩))
    (.local ⟨0, by decide⟩)
  bounded := by decide

/-- **Kernel-checked representative.**
* Production decompile gives the `run` module whose body is exactly the statements
  `let x_2: i64;`, then `x_2 = x_0 + x_1;`, then the value `x_2 * x_2 - x_0;`.
* Production `RoundTrip.sourcePrefix` reads the rendered text back `SameUpToLoc` that AST. -/
theorem lRep_sourcePrefix :
    Convert.decompile (lMod lRep) =
      .ok (boundModuleAst .i64
        [LStmt.wax (n := 3) .i64 (.decl 2),
          LStmt.wax (n := 3) .i64 (.set 2 (.bin .add (.local ⟨0, by decide⟩) (.local ⟨1, by decide⟩))),
          LStmt.wax (n := 3) .i64 (.value (.bin .sub
            (.bin .mul (.local ⟨2, by decide⟩) (.local ⟨2, by decide⟩))
            (.local ⟨0, by decide⟩)))]) ∧
    ∃ p, RoundTrip.sourcePrefix (lMod lRep) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", lRep.toX)]) :=
  ⟨(decompile_l lRep).trans (by rw [ast_l]; rfl), roundTrip_sourcePrefix_l lRep⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
