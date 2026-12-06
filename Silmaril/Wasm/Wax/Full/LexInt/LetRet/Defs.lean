module

public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs

@[expose] public section

/-! # The typed `let` / `return` statements of an operator-tree body

For an integer type `T` and an operator tree `e`:

* `letStmt T e`: `let x_2: T = e`, at expression level 0;
* `retStmt`: `return x_2`.

Each is a `LexStmt`, a statement text and its expected token kinds.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The text `let x_2: T = ` before the tree. -/
def letPre : Silmaril.Wasm.IntType → List Char
  | .i32 => "let x_2: i32 = ".toList
  | .i64 => "let x_2: i64 = ".toList

/-- `let x_2: T = e`. -/
def letStmt (t : Silmaril.Wasm.IntType) (e : OpTree) : LexStmt :=
  ⟨letPre t ++ opText 0 e,
    [.let_, .ident (Decompile.Convert.localName 2), .colon, .ident (tyName t), .equal] ++
      e.kinds 0⟩

/-- `return x_2`. -/
def retStmt : LexStmt :=
  ⟨"return x_2".toList, [.return_, .ident (Decompile.Convert.localName 2)]⟩

end Silmaril.Wasm.Wax.Full.LexInt
