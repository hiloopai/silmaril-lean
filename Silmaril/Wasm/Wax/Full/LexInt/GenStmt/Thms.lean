module

public import Silmaril.Wasm.Wax.Full.LexInt.GenStmt.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GenStmt

/-! # Every generated body statement satisfies the statement-run interface

`stmtLex_gen`: for each integer type `T` and each `GStmt` `s`, `s.lex T` is a `StmtLex`
statement. Its text starts with a non-space scalar and is ASCII, and production `Lex.run` reads
it, before `;`, as its kinds. This covers every index `k`, `j` and every operator tree:

* a flat call `f_j(x_k, …)`;
* `let x_k: T = e`;
* `x_k = e`;
* `return e`;
* `return x_k`;
* the expression statement `e`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

/-- Every generated statement is a `StmtLex` statement. -/
theorem stmtLex_gen (t : Silmaril.Wasm.IntType) (s : GStmt) : StmtLex (s.lex t) :=
  Proofs.Wasm.Wax.Full.LexInt.GenStmt.stmtLex_gen t s

end Silmaril.Wasm.Wax.Full.LexInt
