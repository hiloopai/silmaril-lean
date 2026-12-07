module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatStmtModule

/-! # A closed render→lex→parse consumer of the float-leaf bridge

This covers the parameterless `run` module (`fn f_0: t_0() -> T`, any `SType` `T`) whose body is
any non-empty list of float-leaf statements (`FStmt`): `return <leaf>;` or `<leaf>;`, where each
leaf is any float type and bit pattern (zero, `-0`, subnormal, normal, `±inf`, NaN with any
payload).

`parseString_render_fstmts` composes three parts, with no hypotheses:
* production `Render.render`;
* production `lex`, through the shared `StmtRun.lex_stmtModule`, whose per-statement `StmtLex`
  facts come from `FloatLeafText.seg_fleaf`;
* production `parseTokens`, through `BodyModuleParse.parseTokens_stmtBody`, with the statement
  cursors `statement_return` / `statement_lit` over the float-leaf expression cursors.

The result is the AST `bodyModuleAst T (ss.map FStmt.wax)`, up to locations. `parseTokens_fstmts`
is the token-level part.

This is the first closed consumer of `seg_fleaf`. The renderer prints these leaves at levels 1
and 2, where `fleafKinds` has no parentheses. Leaves inside operators (`ETree`) are not covered.
There is no claim about typing (the statements' types need not match `T`), resolution,
lowering or elaboration.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Token level**: the `run` module with any float-leaf body parses back. -/
theorem parseTokens_fstmts {ts : Array LToken} {st : SType} (ss : List FStmt)
    (h : ts.toList.map (·.tok) =
      stmtModKinds st.name (ss.flatMap fun s => s.kinds ++ [.semi])) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full (ss.map FStmt.wax) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.parseTokens_fstmts ss h

/-- **Render, then production `parseString`**, up to locations. -/
theorem parseString_render_fstmts (st : SType) (s : FStmt) (ss : List FStmt) :
    ∃ str p, Render.render (bodyModuleAst st.full ((s :: ss).map FStmt.wax)) = .ok str ∧
      parseString str = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full ((s :: ss).map FStmt.wax) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.parseString_render_fstmts st s ss

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule
