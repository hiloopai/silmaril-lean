module

public import Silmaril.Wasm.Wax.Full.LexInt.LetRet.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.LetRet

/-! # The typed `let` / `return` statements satisfy the statement-run interface

* `stmtLex_let`: `let x_2: T = e` lexes as `let`, `x_2`, `:`, `T`, `=`, then `OpTree.kinds 0 e`
  (through `OpTree.seg_opTree`), before `;`. This holds for both integer types and every tree.
* `stmtLex_ret`: `return x_2` lexes as `return`, `x_2`, before `;`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `let x_2: T = e` is a `StmtLex` statement. -/
theorem stmtLex_let (t : Silmaril.Wasm.IntType) (e : OpTree) : StmtLex (letStmt t e) :=
  Proofs.Wasm.Wax.Full.LexInt.LetRet.stmtLex_let t e

/-- `return x_2` is a `StmtLex` statement. -/
theorem stmtLex_ret : StmtLex retStmt := Proofs.Wasm.Wax.Full.LexInt.LetRet.stmtLex_ret

end Silmaril.Wasm.Wax.Full.LexInt
