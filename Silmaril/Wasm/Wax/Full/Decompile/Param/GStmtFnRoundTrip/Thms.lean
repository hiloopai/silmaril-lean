module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGStmtFnRoundTrip

/-! # Generated calls, `let`, assignment and `return` in function bodies

`stmtRT_g t s`: **every generated statement** `s : GStmt` satisfies #9770's statement contract
`StmtRT`. The generated statements are:
* flat calls `f_j(x_k, …)`;
* `let x_k: T = e`;
* `x_k = e`;
* `return e`;
* `return x_k`;
* operator-tree statements.

Here `e` is any operator tree over the parameters, of any size. Through
`FnBodyRoundTrip.fieldRT_fn` and `parseString_render_mixedFn`:
* function bodies may hold **any non-empty mix** of these statements and the `BTree` and `if`
  statements (`stmtRT_b`, `stmtRT_i`);
* any number of such functions, among any other `FieldRT` fields, round-trip through production
  `Render.render`, `lex` and `parseString` (or `parseBytes` on the UTF-8), up to
  `relocModule Loc.dummy`, with no caller fuel.

**Reuse.** The proof composes the existing `GStmt`/`BStmt` lemmas, read-only, with no change to
them:
* the render step `BStmtText.render_gstmt` and `gstmt_startsWithBlock`;
* the lexer step `BStmtText.stmtLex_g`;
* the parser step `BStmtParse.frun_bstmt`, at any fuel from `BStmt.fuel`;
* the size bound `BStmtParse.fuel_le` (at most `16` per token plus `18`, within `64` per token).

**Bounds.**
* The names are generated (`x_k`, `f_j`); this is not name resolution.
* The renderer rejects compound assignment.
* Nested calls are not covered: they lex and render (`LexInt.Call`), but there is no parser
  cursor for them yet.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

/-- **Every generated statement** satisfies the statement contract. -/
theorem stmtRT_g (t : IntType) (s : GStmt) : StmtRT (gStmt t s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.stmtRT_g t s

end Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip
