module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCExprLCall

/-! # The `LCall` family's source round trip

**Statements.** Two new function-body statements satisfy the statement contract `StmtRT`:
* `stmtRT_decl`: the declaration `let x_k: T` (no initializer). It reuses `DFn`'s render and lexer
  steps and the parser's `statement_let_decl`;
* `stmtRT_set`: the write `x_k = e` for every `CExpr` `e` (literals, operators and calls of any
  arity). It reuses `CExprText.seg_c`/`render_c`, `CExprParse.frun_expr_c` and `statement_set`.

**Module round trip, no premises** (`parseString_render_lcAst`, `parseBytes_render_lcAst`). For
every list of `LCFn`s, production `Render.render (lcAst fs)` succeeds, and production
`parseString` (resp. `parseBytes` of the UTF-8) returns `p` with
`relocModule Loc.dummy p = lcAst fs`. Each function's body declares its locals, writes them with
expressions that read any parameter or local and make calls, then gives the value. The only
conditions are `LCFn`'s own fields (`2 + nl < 2 ^ 32`, local indices in range by `Fin`).

**Lowering seam** (`lowerModule_of_task`). Given `Task.lowerLC fs`, the parsed module lowers to
`multiLowered (lcFns fs)`, the model that `LCallResolve`/`LCallValid` and `LCallWat` start from.
`Task.lowerLC` is stated here, not proved; it is discharged by `LCallBody.lowerModule_lcAst`,
under that theorem's production `Elab`/`Lower` dispatch cap `hd`.

**Not claimed.** The lowering itself. **This is not a `Convert.decompile` theorem**: nothing here
says the decompiler returns `lcAst fs` (that is `LCallDecompile.decompile_lcMod`, and the cycle
through bytes is `LCallCycle.decompileBytes_render_lcAst`; the shape follows `LFn`'s
`lStmts`/`LStmt.wax` and `ktreesAst`'s fields). Also not claimed: name resolution beyond
the re-read spellings, and `f()` or other arities inside `LCTree` (the `CExpr` statements accept
them; the family does not have them). This is a source round trip up to locations, not full
grammar coverage.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

/-- **The declaration `let x_k: T`** is a function-body statement. -/
theorem stmtRT_decl (t : Silmaril.Wasm.IntType) (k : Nat) : StmtRT (declStmt t k) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprLCall.stmtRT_decl t k

/-- **The write `x_k = e`**, for every `CExpr` `e`, is a function-body statement. -/
theorem stmtRT_set (k : Nat) (e : CExpr) : StmtRT (setStmt k e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprLCall.stmtRT_set k e

/-- The fields' targets are the expected source AST. -/
theorem targets_lcRts (fs : List (String × LCFn)) :
    (lcRts fs).map (fun p => p.1.target) = lcAst fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprLCall.targets_lcRts fs

/-- **Render, then `parseString`**, for every `LCall` module. -/
theorem parseString_render_lcAst (fs : List (String × LCFn)) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = lcAst fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprLCall.parseString_render fs

/-- **Render, then `parseBytes` of the UTF-8**, for every `LCall` module. -/
theorem parseBytes_render_lcAst (fs : List (String × LCFn)) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = lcAst fs :=
  parseString_render_lcAst fs

/-- The same, in the `SameUpToLoc` form that lowering-side theorems take as their premise. -/
theorem parseBytes_render_lcAst_same (fs : List (String × LCFn)) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      SameUpToLoc p (lcAst fs) :=
  let ⟨s, p, hr, hp, hl⟩ := parseBytes_render_lcAst fs
  ⟨s, p, hr, hp, (sameUpToLoc_iff Loc.dummy).2 (by rw [hl, ← hl, relocModule_relocModule])⟩

/-- **Through the lowering seam**: given `Task.lowerLC fs`, the parsed source lowers to the
family's lowered model. -/
theorem lowerModule_of_task {fs : List (String × LCFn)} (hL : Task.lowerLC fs) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Lower.lowerModule p = .ok (multiLowered (lcFns fs)) :=
  let ⟨s, p, hr, hp, hl⟩ := parseBytes_render_lcAst_same fs
  ⟨s, p, hr, hp, hL p hl⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall
