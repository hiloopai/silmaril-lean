module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGenCallParse

/-! # Nested generated calls: production parse, and calls as function-body statements

`LexInt.GenCall` is the generated call grammar: a name `x_k`, or `f_j(a₁, …, aₖ)` whose arguments
(possibly none) are again generated calls, **nested to any depth**. The lexer
(`LexInt.Call.seg_gen`) and the renderer (`LexInt.Call.render_gen`) already covered it. Until now
only flat calls had a parser cursor. This topic adds the parser, and through #9770's interface the
full source round trip.

* **`frun_expr_gen`**: production `expr ts (n + 8 * gcSize g) 0 false` reads `g.kinds` before any
  level-zero stop `u` (`Stops 0 u`: `;`, `)`, `]`, `}`, `,`). It returns an instruction relocating
  to `g.wax`, of kind `.plain` (a name) or `.call`.
  * Any cursor, suffix and token locations.
  * The fuel comes from the size: `gcSize` counts the names. There is no caller cap; `n` is free.
  * **Proof:** strong induction on `gcSize`. A call is its callee identifier then `argList`
    (`ArgListParse.expr_call`). Its arguments form an `ArgSeq` built by list induction, each
    read by the induction hypothesis at a strictly smaller size, before `,` or `)`.
* **`stmtRT_c g`**: every generated call (or name) is a `FnBodyRoundTrip.StmtRT` statement
  (`cStmt g`), so through `fieldRT_fn` and `parseString_render_mixedFn` /
  `parseBytes_render_mixedFn`:
  * nested-call statements join function bodies, mixed with the `GStmt`, `BTree` and `if`
    statements;
  * modules of any number of such functions round-trip through production `Render.render`,
    `lex` and `parseString`, up to `relocModule Loc.dummy`.

**A source round trip is not name resolution.** These theorems say the rendered text is read back
to the same AST: the same callee spelling `f_j`, the same argument names `x_k`, the same nesting.
They say nothing about whether `f_j` is a declared function, whether `x_k` is in scope, or whether
arities and types agree. Those belong to elaboration and validation.

**Bounds.**
* Callees are generated identifiers `f_j`, and leaves are generated names `x_k`.
* No other argument forms are covered: literals, operators, blocks or field reads.
* The cursor is stated before level-zero stops. Calls inside operator chains go through the
  shared operator loop and are not covered here.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

/-- The size counts at most one name per token. -/
theorem gcSize_le_kinds (g : GenCall) : gcSize g ≤ g.kinds.length :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GenCallParse.size_le_kinds g

/-- **Nested generated calls** are read by production `expr` before any level-zero stop, at a
fuel linear in their size. -/
theorem frun_expr_gen {ts : Array LToken} (g : GenCall) (n i : Nat) (u : Token) (r : List Token)
    (h : (KL ts).drop i = g.kinds ++ u :: r) (hu : Stops 0 u) :
    ∃ x k, frun (expr ts (n + 8 * gcSize g) 0 false) i = .ok ((x, k), i + g.kinds.length) ∧
      relocInstr Loc.dummy x = g.wax ∧ (k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GenCallParse.frun_expr_gen g n i u r h hu

/-- **Every generated call** satisfies the statement contract. -/
theorem stmtRT_c (g : GenCall) : StmtRT (cStmt g) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GenCallParse.stmtRT_c g

end Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse
